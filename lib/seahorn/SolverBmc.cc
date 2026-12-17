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

std::string SolverBmcEngine::unsatCore(ExprVector &out, unsigned timeout_ms) {
  if (m_result != solver::SolverResult::UNSAT)
    return "the last answer was not unsat";
  if (!m_new_smt_solver->enable_assertion_cores())
    return "this solver gives no cores of assertions";
  unsigned limit = timeout_ms;
  if (m_timeout_ms > 0 && (limit == 0 || m_timeout_ms < limit))
    limit = m_timeout_ms;
  m_new_smt_solver->set_timeout(limit);
  solver::SolverResult r = m_new_smt_solver->check();
  m_new_smt_solver->set_timeout(m_timeout_ms);
  if (r == solver::SolverResult::SAT)
    ERR << "with cores on, the check answered sat after unsat without them: "
           "one of the two answers is wrong";
  if (r != solver::SolverResult::UNSAT)
    return std::string("with cores on, the check answered ") + answerName(r);
  ExprVector core;
  m_new_smt_solver->unsat_core(core);
  if (core.empty())
    return "the solver gave an empty core";
  std::unique_ptr<solver::Solver> fresh;
#ifdef WITH_BITWUZLA
  if (m_solver_kind == solver::SolverKind::BITWUZLA)
    fresh = std::make_unique<solver::bitwuzla_solver_impl>();
#endif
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

void SolverBmcEngine::encode(bool assert_formula) {

  // -- only run the encoding once
  if (m_semCtx)
    return;

  assert(m_cpg);
  assert(m_fn);

  m_semCtx = m_sem.mkContext(m_ctxState, m_side);
  VCGen vcgen(m_sem);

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
