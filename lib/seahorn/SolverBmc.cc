// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include "seahorn/SolverBmc.hh"
#include "seahorn/Transforms/Instrumentation/ShadowMemDsa.hh"
#include "seahorn/UfoOpSem.hh"

#include "llvm/ADT/STLExtras.h"
#include "llvm/IR/DebugInfo.h"
#include "llvm/IR/DebugLoc.h"
#include "llvm/Support/CommandLine.h"

#include "seahorn/Bmc.hh"
#include "seahorn/CallUtils.hh"
#include "seahorn/Expr/ExprLlvm.hh"
#include "seahorn/Support/SeaDebug.h"

#include <algorithm>
#include <iterator>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace seahorn {
/* use options from Bmc.cc*/
extern std::string BmcSmtLogic;
extern std::string BmcSmtTactic;
} // namespace seahorn

namespace seahorn {
SolverBmcEngine::SolverBmcEngine(OperationalSemantics &sem,
                                 solver::SolverKind solver_kind)
    : m_sem(sem), m_efac(sem.efac()), m_result(solver::SolverResult::UNKNOWN),
      m_cpg(nullptr), m_fn(nullptr),
      m_solver_kind(solver_kind), m_ctxState(m_efac) {

  if (m_solver_kind == solver::SolverKind::Z3) {
    LOG("bmc", INFO << "bmc using Z3";);
    z3n_set_param(":model.compact", false);
    if (BmcSmtTactic != "default")
      z3n_set_param(":tactic.default_tactic", BmcSmtTactic.c_str());
    m_new_smt_solver = std::make_unique<solver::z3_solver_impl>(sem.efac());
  } else if (m_solver_kind == solver::SolverKind::YICES2) {
    LOG("bmc", INFO << "bmc using Yices2";);
#ifdef WITH_YICES2
    const char *logic = (BmcSmtLogic == "ALL") ? nullptr : BmcSmtLogic.c_str();
    m_new_smt_solver =
        std::make_unique<solver::yices_solver_impl>(sem.efac(), logic);
#else
    ERR << "No yices2 fiound. Compile SeaHorn with YICES2_HOME option!";
    std::exit(1);
#endif
  } else if (m_solver_kind == solver::SolverKind::BITWUZLA) {
    LOG("bmc", INFO << "bmc using Bitwuzla";);
#ifdef WITH_BITWUZLA
    m_new_smt_solver = std::make_unique<solver::bitwuzla_solver_impl>();
#else
    ERR << "No Bitwuzla found. Compile SeaHorn with BITWUZLA_HOME option!";
    std::exit(1);
#endif
  } else {
    ERR << "Unsupported SMT solver requested\n";
    std::exit(1);
  }
}

void SolverBmcEngine::addCutPoint(const CutPoint &cp) {
  if (m_cps.empty()) {
    m_cpg = &cp.parent();
    m_fn = cp.bb().getParent();
  }

  assert(m_cpg == &cp.parent());
  m_cps.push_back(&cp);
}

solver::SolverResult SolverBmcEngine::solve() {
  encode();
  m_result = m_new_smt_solver->check();
  return m_result;
}

// -- plan 3.3: the core comes from a second check, so the answer printed is
// -- the first check's, made without cores (turning them on changes
// -- Bitwuzla's preprocessing). As the direct engine does (Bmc.cc), at the
// -- cost of another check, only when a core is asked for. With cores on,
// -- Bitwuzla turns off variable substitution, so the second check can take
// -- far longer than the first (a*c == c*b from a == b: 0.2 s, then no end):
// -- hence its limit. The core is then checked alone in a fresh solver, so
// -- a core is given only if it is unsat (Bitwuzla's own check of its cores
// -- is off in release builds, and ignores time limits)
static const char *answerName(solver::SolverResult r) {
  return r == solver::SolverResult::SAT       ? "sat"
         : r == solver::SolverResult::UNSAT   ? "unsat"
         : r == solver::SolverResult::UNKNOWN ? "unknown"
                                              : "error";
}

/// A new solver of kind \p k for a confirmation, or null if there is none
static std::unique_ptr<solver::Solver> freshSolver(solver::SolverKind k) {
#ifdef WITH_BITWUZLA
  if (k == solver::SolverKind::BITWUZLA)
    return std::make_unique<solver::bitwuzla_solver_impl>();
#endif
  return nullptr;
}

unsigned SolverBmcEngine::secondLimit(unsigned timeout_ms) const {
  unsigned limit = timeout_ms;
  if (m_timeout_ms > 0 && (limit == 0 || m_timeout_ms < limit))
    limit = m_timeout_ms;
  return limit;
}

solver::SolverResult SolverBmcEngine::recheck(unsigned limit) {
  m_new_smt_solver->set_timeout(limit);
  solver::SolverResult r = m_new_smt_solver->check();
  m_new_smt_solver->set_timeout(m_timeout_ms);
  return r;
}

std::string SolverBmcEngine::unsatCore(ExprVector &out, unsigned timeout_ms) {
  if (m_result != solver::SolverResult::UNSAT)
    return "the last answer was not unsat";
  if (!m_new_smt_solver->enable_assertion_cores())
    return "this solver gives no cores of assertions";
  unsigned limit = secondLimit(timeout_ms);
  solver::SolverResult r = recheck(limit);
  if (r == solver::SolverResult::SAT)
    ERR << "with cores on, the check answered sat after unsat without them: "
           "one of the two answers is wrong";
  if (r != solver::SolverResult::UNSAT)
    return std::string("with cores on, the check answered ") + answerName(r);
  ExprVector core;
  m_new_smt_solver->unsat_core(core);
  if (core.empty())
    return "the solver gave an empty core";
  std::unique_ptr<solver::Solver> fresh = freshSolver(m_solver_kind);
  if (!fresh)
    return "this solver cannot check a core alone";
  fresh->set_timeout(limit);
  for (Expr e : core)
    fresh->add(e);
  r = fresh->check();
  if (r == solver::SolverResult::SAT)
    ERR << "the solver's unsat core is sat on its own: no core is given";
  if (r != solver::SolverResult::UNSAT)
    return std::string("the core alone answered ") + answerName(r);
  out.insert(out.end(), core.begin(), core.end());
  return "";
}

// -- plan 3.4: interpolants come from a second check with interpolants on (a
// -- new Bitwuzla instance), as cores do, so the answer printed is the first
// -- check's. The side conditions are split by block, in the order VCGen
// -- encoded them, so each interpolant is a fact about the state after a
// -- block that is enough to make the rest unsat. Bitwuzla calls its
// -- interpolants experimental and checks them only on request
// -- (DBG_CHECK_INTERPOLANT), so confirmInterpolants() checks them before
// -- they are given; each of its checks holds one increment and two
// -- interpolants, so it is small.

/// The constants in \p e (as bind::IsConst), added to \p out. Without
/// recursion: side conditions can be deep (a long chain of stores).
static void constantsOf(Expr e, ExprSet &out) {
  std::vector<ENode *> todo{e.get()};
  std::unordered_set<ENode *> seen;
  while (!todo.empty()) {
    ENode *n = todo.back();
    todo.pop_back();
    if (!seen.insert(n).second)
      continue;
    Expr x(n);
    if (bind::IsConst()(x)) {
      out.insert(x);
      continue;
    }
    for (auto it = n->args_begin(), end = n->args_end(); it != end; ++it)
      todo.push_back(*it);
  }
}

std::string
SolverBmcEngine::blockIncrements(const std::vector<size_t> &ends,
                                 const ExprVector &side,
                                 std::vector<ExprVector> &incs) {
  for (size_t b = 0, n = ends.size(); b < n; ++b)
    if (ends[b] > side.size() || (b > 0 && ends[b] < ends[b - 1]))
      return "the side condition shrank while it was encoded (a branch on a "
             "constant clears it), so its blocks cannot be told apart";
  if (ends.empty())
    return "no block was encoded";
  ExprSet seen;
  std::vector<ExprVector> out(ends.size());
  size_t start = 0;
  for (size_t b = 0, n = ends.size(); b < n; ++b) {
    for (size_t k = start; k < ends[b]; ++k)
      if (seen.insert(side[k]).second)
        out[b].push_back(side[k]);
    start = ends[b];
  }
  for (size_t k = start; k < side.size(); ++k)
    if (seen.insert(side[k]).second)
      out.back().push_back(side[k]);
  incs = std::move(out);
  return "";
}

std::string
SolverBmcEngine::confirmInterpolants(const std::vector<ExprVector> &incs,
                                     const ExprVector &itps, SolverKind kind,
                                     unsigned limit_ms, ExprFactory &efac) {
  if (incs.empty() || itps.size() + 1 != incs.size())
    return "the solver gave " + std::to_string(itps.size()) +
           " interpolants for " + std::to_string(incs.size()) + " increments";

  // -- each interpolant over constants of both sides: those first used in
  // -- an increment of A and last used in one of B
  std::unordered_map<Expr, std::pair<size_t, size_t>> uses;
  for (size_t b = 0, n = incs.size(); b < n; ++b) {
    ExprSet cs;
    for (Expr e : incs[b])
      constantsOf(e, cs);
    for (Expr c : cs) {
      auto ins = uses.insert({c, {b, b}});
      if (!ins.second)
        ins.first->second.second = b;
    }
  }
  for (size_t j = 0, n = itps.size(); j < n; ++j) {
    ExprSet cs;
    constantsOf(itps[j], cs);
    for (Expr c : cs) {
      auto it = uses.find(c);
      if (it == uses.end() || it->second.first > j ||
          it->second.second <= j) {
        ERR << "the solver's interpolant " << j << " uses " << *c
            << ", which is not in both sides: no interpolants are given";
        return "interpolant " + std::to_string(j) +
               " uses a constant that is not in both sides";
      }
    }
  }

  // -- the chain, each link in a fresh solver
  for (size_t j = 0, n = incs.size(); j < n; ++j) {
    std::unique_ptr<solver::Solver> fresh = freshSolver(kind);
    if (!fresh)
      return "this solver cannot confirm interpolants";
    fresh->set_timeout(limit_ms);
    fresh->add(j == 0 ? mk<TRUE>(efac) : itps[j - 1]);
    for (Expr e : incs[j])
      fresh->add(e);
    fresh->add(mk<NEG>(j + 1 == n ? mk<FALSE>(efac) : itps[j]));
    solver::SolverResult r = fresh->check();
    if (r == solver::SolverResult::SAT) {
      ERR << "the solver's interpolants are wrong: the one before increment "
          << j << " with it does not imply the one after: no interpolants "
                  "are given";
      return "confirming increment " + std::to_string(j) + " answered sat";
    }
    if (r != solver::SolverResult::UNSAT)
      return "confirming increment " + std::to_string(j) + " answered " +
             answerName(r);
  }
  return "";
}

std::string
SolverBmcEngine::checkInterpolantsWithZ3(const std::vector<ExprVector> &incs,
                                         const ExprVector &itps,
                                         unsigned limit_ms, ExprFactory &efac) {
  if (incs.size() != itps.size() + 1)
    return "BAD 0 " + std::to_string(itps.size()) + " interpolants for " +
           std::to_string(incs.size()) + " increments";
  std::string unknown;
  auto unsat = [&](const ExprVector &es, size_t j,
                   const char *what) -> std::string {
    solver::z3_solver_impl z3(efac);
    z3.set_timeout(limit_ms);
    for (Expr e : es)
      z3.add(e);
    SolverResult r = z3.check();
    if (r == SolverResult::UNSAT)
      return "";
    return (r == SolverResult::SAT ? "BAD " : "UNKNOWN ") + std::to_string(j) +
           " " + what;
  };
  // -- the constants of each side, by increment (expr::filter, not the
  // -- engine's constantsOf(), so that this check does not share its code)
  std::vector<ExprSet> consts(incs.size());
  for (size_t b = 0; b < incs.size(); ++b)
    for (Expr e : incs[b])
      expr::filter(e, bind::IsConst(),
                   std::inserter(consts[b], consts[b].begin()));
  for (size_t j = 0; j < itps.size(); ++j) {
    Expr I = itps[j];
    ExprVector A, B;
    ExprSet inA, inB, used;
    for (size_t b = 0; b < incs.size(); ++b) {
      ExprVector &side = b <= j ? A : B;
      side.insert(side.end(), incs[b].begin(), incs[b].end());
      ExprSet &cs = b <= j ? inA : inB;
      cs.insert(consts[b].begin(), consts[b].end());
    }
    expr::filter(I, bind::IsConst(), std::inserter(used, used.begin()));
    for (Expr c : used)
      if (!inA.count(c) || !inB.count(c))
        return "BAD " + std::to_string(j) + " not over shared constants";
    ExprVector a = A;
    a.push_back(mk<NEG>(I));
    ExprVector b = B;
    b.push_back(I);
    ExprVector step = incs[j];
    if (j > 0)
      step.push_back(itps[j - 1]);
    step.push_back(mk<NEG>(I));
    for (auto [es, what] : {std::make_pair(&a, "A does not imply it"),
                            std::make_pair(&b, "it is consistent with B"),
                            std::make_pair(&step, "not inductive")}) {
      std::string v = unsat(*es, j, what);
      if (v.rfind("BAD", 0) == 0)
        return v;
      if (!v.empty() && unknown.empty())
        unknown = v;
    }
  }
  return unknown.empty() ? "OK" : unknown;
}

bool SolverBmcEngine::printsWithin(Expr e, size_t cap,
                                   std::unordered_map<ENode *, size_t> &size) {
  std::vector<std::pair<ENode *, bool>> todo{{e.get(), false}};
  while (!todo.empty()) {
    auto [n, ready] = todo.back();
    todo.pop_back();
    if (size.count(n))
      continue;
    if (!ready) {
      todo.push_back({n, true});
      for (auto it = n->args_begin(), end = n->args_end(); it != end; ++it)
        if (!size.count(*it))
          todo.push_back({*it, false});
      continue;
    }
    size_t s = 1;
    for (auto it = n->args_begin(), end = n->args_end(); it != end; ++it)
      s = std::min(cap + 1, s + size.at(*it));
    size[n] = s;
  }
  return size.at(e.get()) <= cap;
}

void SolverBmcEngine::printBounded(llvm::raw_ostream &os, Expr e, size_t cap,
                                   std::unordered_map<ENode *, size_t> &size) {
  if (printsWithin(e, cap, size))
    os << *e;
  else
    os << "(not printed: " << dagSize(e) << " nodes as a DAG, more than " << cap
       << " as a tree)";
}

std::string SolverBmcEngine::interpolants(std::vector<Interpolant> &out,
                                          unsigned timeout_ms) {
  m_itpIncrements.clear();
  if (m_result != solver::SolverResult::UNSAT)
    return "the last answer was not unsat";
  if (m_blockEnds.size() < 2)
    return "the formula has fewer than two blocks";
  // -- one increment per block (before the second check: it can refuse)
  std::vector<size_t> ends;
  for (const VCGen::BlockEnd &be : m_blockEnds)
    ends.push_back(be.second);
  std::vector<ExprVector> incs;
  std::string why = blockIncrements(ends, m_side, incs);
  if (!why.empty())
    return why;
  if (!m_new_smt_solver->enable_interpolants())
    return "this solver gives no interpolants";
  unsigned limit = secondLimit(timeout_ms);
  solver::SolverResult r = recheck(limit);
  if (r == solver::SolverResult::SAT)
    ERR << "with interpolants on, the check answered sat after unsat without "
           "them: one of the two answers is wrong";
  if (r != solver::SolverResult::UNSAT)
    return std::string("with interpolants on, the check answered ") +
           answerName(r);
  m_itpIncrements = incs;

  std::vector<ExprVector> parts(incs.begin(), incs.end() - 1);
  ExprVector itps;
  why = m_new_smt_solver->interpolants(parts, itps);
  if (!why.empty())
    return why;
  why = confirmInterpolants(incs, itps, m_solver_kind, limit, m_efac);
  if (!why.empty())
    return why;
  for (size_t j = 0, n = itps.size(); j < n; ++j)
    out.push_back({m_blockEnds[j].first, itps[j]});
  return "";
}

void SolverBmcEngine::encode(bool assert_formula) {

  // -- only run the encoding once
  if (m_semCtx)
    return;

  assert(m_cpg);
  assert(m_fn);

  m_semCtx = m_sem.mkContext(m_ctxState, m_side);
  VCGen vcgen(m_sem);
  vcgen.recordBlockEnds(&m_blockEnds);

  // first state is the state in which execution starts
  m_states.push_back(m_semCtx->values());

  // -- for every pair of cut-points
  const CutPoint *prev = nullptr;
  for (const CutPoint *cp : m_cps) {
    if (prev) {
      const CpEdge *edg = m_cpg->getEdge(*prev, *cp);
      assert(edg);
      m_edges.push_back(edg);

      // generate vc for current edge
      vcgen.genVcForCpEdge(*m_semCtx, *edg);
      // store a copy of the state at the end of execution
      m_states.push_back(m_semCtx->values());
    }
    prev = cp;
  }

  if (assert_formula) {
    for (Expr v : m_side)
      m_new_smt_solver->add(v);
  }
}

void SolverBmcEngine::reset() {
  m_cps.clear();
  m_cpg = nullptr;
  m_fn = nullptr;
  m_new_smt_solver->reset();

  m_side.clear();
  m_states.clear();
  m_edges.clear();
  m_blockEnds.clear();
  m_itpIncrements.clear();
}

/// output current path condition in SMT-LIB2 format
raw_ostream &SolverBmcEngine::toSmtLib(raw_ostream &out) {
  encode();
  m_new_smt_solver->to_smt_lib(out);
  return out;
}

SolverBmcTraceTy SolverBmcEngine::getTrace() {
  assert(m_result == solver::SolverResult::SAT);
  auto model = m_new_smt_solver->get_model();
  return SolverBmcTraceTy(*this, model);
}

} // namespace seahorn
