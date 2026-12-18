// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#pragma once

#include "llvm/IR/Function.h"

#include "llvm/Support/raw_ostream.h"
#include <functional>

#include "seahorn/Bmc.hh"
#include "seahorn/Expr/Expr.hh"
#include "seahorn/Expr/Smt/EZ3.hh"
#include "seahorn/Expr/Smt/Solver.hh"
#include "seahorn/Expr/Smt/Z3SolverImpl.hh"

#ifdef WITH_YICES2
#include "seahorn/Expr/Smt/Yices2SolverImpl.hh"
#endif

#ifdef WITH_BITWUZLA
#include "seahorn/Expr/Smt/BitwuzlaSolverImpl.hh"
#endif

#include "seahorn/Analysis/CutPointGraph.hh"
#include "seahorn/OperationalSemantics.hh"
#include "seahorn/VCGen.hh"

namespace seahorn {
using namespace expr;
using namespace solver;

class SolverBmcEngine;
using SolverBmcTraceTy = BmcTrace<SolverBmcEngine, Solver::model_ref>;

class SolverBmcEngine {
protected:
  /// symbolic operational semantics
  OperationalSemantics &m_sem;
  /// \brief Context for OperationalSemantics
  OpSemContextPtr m_semCtx;

  /// expression factory
  ExprFactory &m_efac;

  /// last result
  SolverResult m_result;

  /// cut-point trace
  SmallVector<const CutPoint *, 8> m_cps;

  /// symbolic states corresponding to m_cps
  std::vector<SymStore> m_states;
  /// edge-trace corresponding to m_cps
  SmallVector<const CpEdge *, 8> m_edges;

  const CutPointGraph *m_cpg;
  const llvm::Function *m_fn;

  // main solver
  SolverKind m_solver_kind;
  std::unique_ptr<Solver> m_new_smt_solver;
  // simplifying solver that only relies on z3
  // std::unique_ptr<Solver> m_simp_smt_solver;

  SymStore m_ctxState;
  /// path-condition for m_cps
  ExprVector m_side;
  /// the limit of setTimeout() (0: none)
  unsigned m_timeout_ms = 0;
  /// each block encode() encoded, with the size of m_side after it
  std::vector<VCGen::BlockEnd> m_blockEnds;
  /// the increments of the last interpolants() call; see itpIncrements()
  std::vector<ExprVector> m_itpIncrements;

  /// the limit of a second check (cores, interpolants): the smaller of
  /// \p timeout_ms and setTimeout()'s limit, where 0 means none
  unsigned secondLimit(unsigned timeout_ms) const;
  /// the check again, under \p limit; setTimeout()'s limit is restored after
  SolverResult recheck(unsigned limit);

public:
  SolverBmcEngine(OperationalSemantics &sem,
                  SolverKind solver_kind = SolverKind::Z3);
  virtual ~SolverBmcEngine() = default;

  void addCutPoint(const CutPoint &cp);

  virtual OperationalSemantics &sem() { return m_sem; }

  /// constructs the path condition
  virtual void encode(bool assert_formula = true);

  /// checks satisfiability of the path condition
  virtual SolverResult solve();

  /// After solve() answered UNSAT: turns on the solver's cores of
  /// assertions, checks again, and on UNSAT takes the side conditions in the
  /// solver's core (a core, not necessarily a minimal one). Then checks them
  /// alone in a fresh solver of the same kind, and appends them to \p out
  /// only if that check is UNSAT too. Each of the two checks is limited to
  /// \p timeout_ms (0: none), or to setTimeout()'s limit if that is smaller
  /// and not 0. Returns "" with the core, or why there is none (\p out
  /// unchanged): the last answer was not unsat, the solver gives no cores of
  /// assertions, either check was not unsat, or the core was empty.
  /// result() stays solve()'s answer; setTimeout()'s limit is restored.
  std::string unsatCore(ExprVector &out, unsigned timeout_ms = 0);

  /// A sequence interpolant: a formula over the state after a block
  struct Interpolant {
    /// the last block whose side conditions are in A
    const llvm::BasicBlock *after;
    Expr itp;
  };
  /// After solve() answered UNSAT: turns on the solver's interpolants,
  /// checks again, and splits the side conditions into one increment per
  /// block encode() encoded (what the block added; each Expr in its first
  /// block). For each block but the last, \p out gets I with A -> I and
  /// I & B unsat, where A is that block's increment and those before it,
  /// and B the rest. Before giving them, a fresh solver of the same kind
  /// confirms, with true before the first and false after the last, that
  /// each I with the next increment implies the next I (so each is an
  /// interpolant), and each I is checked to use only constants of both A
  /// and B. Each check is limited to \p timeout_ms (0: none), or to
  /// setTimeout()'s limit if that is smaller and not 0. Returns "" with the
  /// sequence, or why there is none (\p out unchanged): the last answer was
  /// not unsat, the solver gives no interpolants or refuses, a check was not
  /// unsat, or a confirmation failed. result() stays solve()'s answer.
  std::string interpolants(std::vector<Interpolant> &out,
                           unsigned timeout_ms = 0);
  /// The increments of the last interpolants() call that got as far as
  /// asking the solver, in order: one per Interpolant, then B of the last
  std::vector<ExprVector> &itpIncrements() { return m_itpIncrements; }

  /// The parts of interpolants(), public for the unit tests:
  ///
  /// Splits \p side into one increment per block, where \p ends[b] is the
  /// size of the side condition after block b: what each block added, each
  /// Expr in its first block; anything after the last end joins the last.
  /// Returns "" with \p incs, or why not (\p incs unchanged): the ends
  /// decrease or pass the side's size, which happens when the side
  /// condition is cleared while encoding (a branch on a constant), so the
  /// blocks cannot be told apart.
  static std::string blockIncrements(const std::vector<size_t> &ends,
                                     const ExprVector &side,
                                     std::vector<ExprVector> &incs);
  /// Whether \p itps (one fewer than \p incs) is a sequence interpolant of
  /// \p incs: each I_j uses only constants that appear both in increments
  /// 0..j and in increments j+1..n-1, and a fresh solver of kind \p kind,
  /// limited to \p limit_ms (0: none), finds each link I_{j-1} & F_j & !I_j
  /// unsat, with I_{-1} = true and I_{n-1} = false. By induction on j that
  /// gives A_j -> I_j, and backwards I_j & B_j unsat. Returns "" if so, or
  /// why not; logs an error when a link is sat or a constant is not shared
  /// (the solver gave a wrong sequence).
  static std::string confirmInterpolants(const std::vector<ExprVector> &incs,
                                         const ExprVector &itps,
                                         SolverKind kind, unsigned limit_ms,
                                         ExprFactory &efac);
  /// Z3's verdict on interpolants \p itps of increments \p incs
  /// (--horn-bmc-check-itp), on the full partitions and apart from
  /// confirmInterpolants(): for each I_j, over constants of both A_j
  /// (increments 0..j) and B_j (the rest), A_j & !I_j, I_j & B_j, and
  /// I_{j-1} & F_j & !I_j each unsat in a fresh Z3 limited to \p limit_ms.
  /// "OK", or "BAD J what" / "UNKNOWN J what" for the first problem (a BAD
  /// before any UNKNOWN)
  static std::string checkInterpolantsWithZ3(const std::vector<ExprVector> &incs,
                                             const ExprVector &itps,
                                             unsigned limit_ms,
                                             ExprFactory &efac);
  /// Whether \p e has at most \p cap nodes as a tree (Expr's printer writes
  /// shared subterms out each time). Counts each DAG node once, in \p size
  /// (sizes saturate at cap + 1, so keep one map per cap), without
  /// recursion
  static bool printsWithin(Expr e, size_t cap,
                           std::unordered_map<ENode *, size_t> &size);
  /// Prints \p e to \p os if printsWithin(e, cap), else a placeholder
  /// "(not printed: N nodes as a DAG, more than CAP as a tree)" (plan 3.3:
  /// a core of opsem's memset.symbolic.unaligned.unsat.ll took over 3 GB to
  /// print in 5 s)
  static void printBounded(llvm::raw_ostream &os, Expr e, size_t cap,
                           std::unordered_map<ENode *, size_t> &size);

  /// Plan 3.5: Bitwuzla's bit-blasted formula, in files that writeBitblasted()
  /// leaves in a temporary directory, removed with this object
  struct Bitblasted {
    /// why there is no CNF, or no AIGER file ("" if there is one; for the
    /// AIGER file, also when none was asked for)
    std::string cnf_why, aig_why;
    /// the files, in the temporary directory until keep(); "" if none
    std::string cnf_file, aig_file;
    /// the CNF's header
    uint64_t vars = 0, clauses = 0;
    /// the side condition is Booleans and bit-vectors only, so the CNF
    /// holds all of it (otherwise, the last abstraction Bitwuzla solved)
    bool exact = false;
    /// the answer of the check that wrote the files
    SolverResult answer = SolverResult::UNKNOWN;
    /// Moves the files there are to \p cnf and \p aiger (an empty name:
    /// that file is not kept). Returns "" or why one could not be moved.
    std::string keep(const std::string &cnf, const std::string &aiger);
    Bitblasted() = default;
    Bitblasted(const Bitblasted &) = delete;
    Bitblasted &operator=(const Bitblasted &) = delete;
    ~Bitblasted();
    /// the temporary directory ("" if none was made)
    std::string dir;
    /// \p name in the temporary directory, registered to be removed if
    /// SeaHorn is killed (llvm::sys::RemoveFileOnSignal) until destruction
    std::string tmp(const std::string &name);

  private:
    std::vector<std::string> m_on_signal;
  };
  enum class AigerFile { None, Ascii, Binary };
  /// Plan 3.5: a fresh solver of kind \p kind (Bitwuzla only, with its
  /// --horn-bw-opt options, abstraction off, and
  /// bitwuzla_solver_impl::write_bitblasted()) checks \p side under
  /// \p limit_ms (0: none), and writes its bit-blasted formula to \p out's
  /// temporary directory: a CNF, and an AIGER file unless \p aiger is None.
  /// \p answer is the main check's. A file stays only if it has the
  /// formula's satisfiability: if the side condition is Booleans and
  /// bit-vectors only (the whole formula, even if that check ran out of
  /// time), or else if that check answered sat or unsat (the last
  /// abstraction it solved). A sat or unsat answer that differs from a
  /// sat or unsat \p answer is an error, and no file stays.
  static void writeBitblasted(const ExprVector &side, SolverKind kind,
                              SolverResult answer, AigerFile aiger,
                              unsigned limit_ms, Bitblasted &out);
  /// The same for this engine's side condition, after solve(), under
  /// setTimeout()'s limit
  void writeBitblasted(AigerFile aiger, Bitblasted &out) {
    writeBitblasted(m_side, m_solver_kind, m_result, aiger, m_timeout_ms,
                    out);
  }
  /// limits each check of the solver to \p ms milliseconds (0: none);
  /// false if the solver cannot (see Solver::set_timeout)
  bool setTimeout(unsigned ms) {
    m_timeout_ms = ms;
    return m_new_smt_solver->set_timeout(ms);
  }

  /// get model if side condition evaluated to sat.
  virtual Solver::model_ref getModel() {
    assert((bool)result());
    return m_new_smt_solver->get_model();
  }

  /// Returns the BMC trace (if available)
  SolverBmcTraceTy getTrace();

  Expr getSymbReg(const llvm::Value &v) {
    Expr reg;
    if (m_semCtx) {
      return m_sem.getSymbReg(v, *m_semCtx);
    }
    return reg;
  }

  // given an Expr encoding of pointer, return only addressable part
  Expr getPtrAddressable(Expr e) {
    if (!m_semCtx)
      return Expr();
    return m_semCtx->ptrToAddr(e);
  }

  Expr getRawMem(Expr e) {
    if (!m_semCtx)
      return Expr();
    return m_semCtx->getRawMem(e);
  }

  /// output current path condition in SMT-LIB2 format
  virtual raw_ostream &toSmtLib(raw_ostream &out);

  /// returns the latest result from solve()
  SolverResult result() { return m_result; }

  /// access to expression factory
  ExprFactory &efac() { return m_efac; }

  /// reset the engine
  void reset();

  /// get side condition
  const ExprVector &getFormula() const { return m_side; }

  /// get cut-point trace
  const SmallVector<const CutPoint *, 8> &getCps() const { return m_cps; }

  /// get edges from the cut-point trace
  const SmallVector<const CpEdge *, 8> &getEdges() const { return m_edges; }

  /// get symbolic states corresponding to the cutpoint trace
  std::vector<SymStore> &getStates() { return m_states; }

  /// Plan 3.8: what solveIncremental() found
  struct IncAnswer {
    /// SAT: a failure at bound; UNKNOWN: the check of bound was unknown;
    /// UNSAT: no failure up to bound, and with complete, none at any bound
    /// (the loop head cannot be visited unreachableVisit times).
    SolverResult answer = SolverResult::UNKNOWN;
    unsigned bound = 0;
    uint64_t unreachableVisit = 0;
    bool complete = false;
  };
  /// How solveIncremental() checks the path out of the loop: in a pushed
  /// scope, or under an assumption literal (with Bitwuzla, assumptions turn
  /// on unsat cores, and cores turn off variable substitution)
  enum class IncMode { Push, Assume };
  /// Plan 3.8, incremental BMC of a loop. The trace given to addCutPoint()
  /// must be the entry E and a loop head H, and \p exit the exit X; bound i
  /// means visiting H i times. For i = 1..\p maxBound: adds E->H (i = 1) or
  /// H->H for good, and stops with a complete UNSAT if H cannot be visited i
  /// times; then checks H->X from that visit (\p mode) and calls
  /// \p onBound(i, answer, ms), ms covering both. Stops at the first SAT or
  /// UNKNOWN. The path E->X (bound 0) is not checked here, so that the
  /// entry block, where opsem sets up the globals, is encoded once. Call it
  /// once, on an engine with nothing encoded. Needs E->H and H->H and
  /// the opsem checks of BmcPass::runIncrementalBmc. After K unsat exits,
  /// check reachability of visit K+1 without checking another exit.
  IncAnswer solveIncremental(
      const CutPoint &exit, unsigned maxBound, IncMode mode,
      const std::function<void(unsigned, SolverResult, long)> &onBound);
};
} // namespace seahorn
