// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#pragma once
/* Generic API for a solver */

#include "seahorn/Expr/ExprLlvm.hh"
#include "seahorn/Expr/Smt/Model.hh"
#include "llvm/ADT/iterator_range.h"

#include <memory>
#include <string>
#include <vector>

namespace llvm {
class raw_ostream;
}

namespace seahorn {
namespace solver {

/** Kind of solver **/
enum class SolverKind { Z3, YICES2, BITWUZLA };

/** Result of the check */
enum class SolverResult {
  /** Formula is satisfiable */
  SAT,
  /** Formula is unsatisfiable */
  UNSAT,
  /** The result is unknown */
  UNKNOWN,
  /** There was an error    */
  ERROR,
};

class Solver {
public:
  
  using model_ref = std::shared_ptr<Model>;
  using expr_const_it_range = llvm::iterator_range<expr::ExprVector::const_iterator>;
  
  Solver() {}
  
  virtual ~Solver() {}

  /* Tell the underlying solver without rtti */
  virtual SolverKind get_kind() const = 0;
  
  /* assert a formula */
  virtual bool add(expr::Expr exp) = 0;
  
  /** Check for satisfiability */
  virtual SolverResult check() = 0;

  /** Check for satisfiability */
  virtual SolverResult check_with_assumptions(const expr_const_it_range& lits) = 0;

  /** Return an unsatisfiable core */
  virtual void unsat_core(expr::ExprVector& out) = 0;

  /** Turn on cores of assertions until reset(): after a later check() that
      answers UNSAT, unsat_core() gives asserted formulas that are unsat
      together. Like add(), it ends the life of models and cores. Returns
      false if this solver cannot give them (then nothing changes). **/
  virtual bool enable_assertion_cores() { return false; }

  /** Turn on interpolants until reset(); see interpolants(). Like add(), it
      ends the life of models and cores. Returns false if this solver cannot
      give them (then nothing changes). **/
  virtual bool enable_interpolants() { return false; }

  /** A sequence of interpolants after a check() that answered UNSAT, with
      interpolants turned on before it: parts[i] is an increment, so A_i is
      the union of parts[0..i] and B_i the other assertions, and out gets
      I_i with A_i -> I_i and I_i & B_i unsat, over symbols of both, for each
      i, as the solver computed them: callers must confirm them before
      relying on them (SolverBmcEngine::confirmInterpolants does). Every
      Expr in a part must be one given to add(), in an open scope. Returns
      "" on success, or why there are none, with out unchanged. **/
  virtual std::string interpolants(const std::vector<expr::ExprVector> &parts,
                                   expr::ExprVector &out) {
    return "this solver gives no interpolants";
  }

  /** Push a context */
  virtual void push() = 0;
  
  /** Pop a context */
  virtual void pop() = 0;

  /** Get a model */
  virtual model_ref get_model() = 0;

  /** Clear all assertions */
  virtual void reset() = 0;

  /** Write asserted formulas to SMT-LIB format **/
  virtual void to_smt_lib(llvm::raw_ostream& o) = 0;

  /** Limit each later check to \p ms milliseconds of wall-clock time (0:
      no limit), as closely as the solver can stop. A check that runs out
      answers UNKNOWN. Returns false if this solver cannot limit its checks
      (then nothing changes). **/
  virtual bool set_timeout(unsigned ms) { return false; }
};
}
}
