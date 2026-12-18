// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#pragma once

#include "seahorn/Expr/Smt/Solver.hh"

#include <cstdint>
#include <string>

namespace seahorn {
namespace bitblast {
/// Plan 3.5: reading back the files of Bitwuzla's bit-blasted formula
/// (bitwuzla_solver_impl::write_bitblasted()), to check them with Z3.

/// The header "p cnf V C" of the DIMACS file \p path (after any comment
/// lines): true with \p vars and \p clauses; false if it has none.
bool dimacsHeader(const std::string &path, uint64_t &vars, uint64_t &clauses);

/// "" if the DIMACS file \p path, after its header, has exactly \p clauses
/// clauses, each ended by 0, with every literal's variable in 1..\p vars;
/// otherwise what is wrong. Bitwuzla does not check its own writes, so a
/// file cut short (a full disk) still has the whole header (plan 3.5 review).
std::string dimacsComplete(const std::string &path, uint64_t vars,
                           uint64_t clauses);

/// Z3's answer on the DIMACS file \p path, whose name must end in .cnf (Z3
/// picks its reader by the extension), under \p timeout_ms (0: none).
/// UNKNOWN, with \p err set, if Z3 cannot read it.
solver::SolverResult z3CheckDimacs(const std::string &path, unsigned timeout_ms,
                                   std::string &err);

/// Writes to \p cnf_path a DIMACS CNF that is satisfiable exactly when some
/// input makes every output of the AIGER file \p aig_path true. The file is
/// combinational (no latches), ASCII ("aag") or binary ("aig"): one variable
/// per AIG variable and one for the constant, three clauses per AND gate
/// and one per output. Returns "" with \p ands and \p outputs, or why the
/// file cannot be read (then \p cnf_path is not written).
std::string aigerToDimacs(const std::string &aig_path,
                          const std::string &cnf_path, uint64_t &ands,
                          uint64_t &outputs);
} // namespace bitblast
} // namespace seahorn
