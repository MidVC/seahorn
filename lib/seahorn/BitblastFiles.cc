// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include "seahorn/BitblastFiles.hh"

#include "z3.h"

#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <vector>

namespace seahorn {
namespace bitblast {

bool dimacsHeader(const std::string &path, uint64_t &vars,
                  uint64_t &clauses) {
  std::ifstream in(path);
  std::string line;
  while (std::getline(in, line)) {
    if (line.empty() || line[0] == 'c')
      continue;
    std::istringstream ls(line);
    std::string p, cnf;
    uint64_t v, c;
    if (ls >> p >> cnf >> v >> c && p == "p" && cnf == "cnf") {
      vars = v;
      clauses = c;
      return true;
    }
    return false;
  }
  return false;
}

std::string dimacsComplete(const std::string &path, uint64_t vars,
                           uint64_t clauses) {
  std::ifstream in(path);
  std::string line;
  bool header = false;
  uint64_t found = 0;
  bool open = false; // -- a clause begun and not ended by 0
  while (std::getline(in, line)) {
    if (line.empty() || line[0] == 'c')
      continue;
    if (!header) {
      if (line[0] != 'p')
        return "no header";
      header = true;
      continue;
    }
    std::istringstream ls(line);
    std::string tok;
    while (ls >> tok) {
      char *end = nullptr;
      long long lit = std::strtoll(tok.c_str(), &end, 10);
      if (tok.empty() || *end != '\0')
        return "not a literal: " + tok;
      if (lit == 0) {
        ++found;
        open = false;
        continue;
      }
      uint64_t v = lit < 0 ? uint64_t(-lit) : uint64_t(lit);
      if (v > vars)
        return "variable " + std::to_string(v) + " above the header's " +
               std::to_string(vars);
      open = true;
    }
  }
  if (in.bad())
    return "cannot read it";
  if (!header)
    return "no header";
  if (open)
    return "the last clause is not ended";
  if (found != clauses)
    return std::to_string(found) + " clauses, the header says " +
           std::to_string(clauses);
  return "";
}

solver::SolverResult z3CheckDimacs(const std::string &path,
                                   unsigned timeout_ms, std::string &err) {
  Z3_config cfg = Z3_mk_config();
  Z3_context ctx = Z3_mk_context(cfg);
  Z3_del_config(cfg);
  // -- errors as codes, not as an abort
  Z3_set_error_handler(ctx, nullptr);
  Z3_solver s = Z3_mk_solver(ctx);
  Z3_solver_inc_ref(ctx, s);
  if (timeout_ms > 0) {
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "timeout"),
                       timeout_ms);
    Z3_solver_set_params(ctx, s, p);
    Z3_params_dec_ref(ctx, p);
  }
  solver::SolverResult r = solver::SolverResult::UNKNOWN;
  Z3_solver_from_file(ctx, s, path.c_str());
  Z3_error_code ec = Z3_get_error_code(ctx);
  if (ec != Z3_OK) {
    err = std::string("z3 cannot read ") + path + ": " +
          Z3_get_error_msg(ctx, ec);
  } else {
    Z3_lbool b = Z3_solver_check(ctx, s);
    r = b == Z3_L_TRUE    ? solver::SolverResult::SAT
        : b == Z3_L_FALSE ? solver::SolverResult::UNSAT
                          : solver::SolverResult::UNKNOWN;
  }
  Z3_solver_dec_ref(ctx, s);
  Z3_del_context(ctx);
  return r;
}

/// One number of a binary AIGER file's AND section: 7 bits a byte, the
/// low ones first, the top bit set on every byte but the last
static bool readDelta(std::istream &in, uint64_t &x) {
  x = 0;
  for (unsigned shift = 0; shift < 64; shift += 7) {
    int c = in.get();
    if (c == EOF)
      return false;
    x |= uint64_t(c & 0x7f) << shift;
    if (!(c & 0x80))
      return true;
  }
  return false;
}

std::string aigerToDimacs(const std::string &aig_path,
                          const std::string &cnf_path, uint64_t &ands,
                          uint64_t &outputs) {
  std::ifstream in(aig_path, std::ios::binary);
  if (!in)
    return "cannot open " + aig_path;
  std::string header;
  if (!std::getline(in, header))
    return "an empty AIGER file";
  std::istringstream hs(header);
  std::string fmt;
  uint64_t M, I, L, O, A;
  if (!(hs >> fmt >> M >> I >> L >> O >> A) || (fmt != "aag" && fmt != "aig"))
    return "not an AIGER header: " + header.substr(0, 40);
  // -- AIGER 1.9 adds bad-state, constraint, justice and fairness counts
  for (uint64_t extra; hs >> extra;)
    if (extra != 0)
      return "an AIGER file with properties (bad states, constraints, ...)";
  if (L != 0)
    return "an AIGER file with latches";
  // -- DIMACS literals are ints; one more variable for the constant
  if (M >= (uint64_t(1) << 30) || I > M || A > M || O > (uint64_t(1) << 30))
    return "an AIGER header out of range: " + header.substr(0, 40);
  const bool binary = fmt == "aig";
  if (binary && M != I + A)
    return "a binary AIGER header with M != I + A";
  auto valid = [&](uint64_t lit) { return lit <= 2 * M + 1; };
  // -- each variable is defined once, by an input or an AND gate
  std::vector<bool> defined(M + 1, false);
  auto define = [&](uint64_t lit) {
    uint64_t v = lit >> 1;
    if (lit < 2 || (lit & 1) || !valid(lit) || defined[v])
      return false;
    defined[v] = true;
    return true;
  };
  auto readNumber = [&](uint64_t &x) {
    std::string line;
    if (!std::getline(in, line))
      return false;
    std::istringstream ls(line);
    return bool(ls >> x);
  };
  if (binary) {
    for (uint64_t i = 1; i <= I; ++i)
      defined[i] = true;
  } else {
    for (uint64_t i = 0; i < I; ++i) {
      uint64_t lit;
      if (!readNumber(lit) || !define(lit))
        return "a bad input line";
    }
  }
  std::vector<uint64_t> outs;
  for (uint64_t i = 0; i < O; ++i) {
    uint64_t lit;
    if (!readNumber(lit) || !valid(lit))
      return "a bad output line";
    outs.push_back(lit);
  }
  std::vector<std::array<uint64_t, 3>> gates;
  for (uint64_t i = 0; i < A; ++i) {
    uint64_t lhs, r0, r1;
    if (binary) {
      lhs = 2 * (I + i + 1);
      uint64_t d0, d1;
      if (!readDelta(in, d0) || !readDelta(in, d1))
        return "truncated AND gates";
      if (d0 > lhs || d1 > lhs - d0)
        return "a bad AND gate";
      r0 = lhs - d0;
      r1 = r0 - d1;
    } else {
      std::string line;
      if (!std::getline(in, line))
        return "missing AND gates";
      std::istringstream ls(line);
      if (!(ls >> lhs >> r0 >> r1))
        return "a bad AND line";
    }
    if (!define(lhs) || !valid(r0) || !valid(r1))
      return "a bad AND gate";
    gates.push_back({lhs, r0, r1});
  }
  // -- every literal used is the constant or a defined variable
  for (auto &g : gates)
    for (uint64_t lit : {g[1], g[2]})
      if ((lit >> 1) != 0 && !defined[lit >> 1])
        return "an AND gate that uses an undefined variable";
  for (uint64_t lit : outs)
    if ((lit >> 1) != 0 && !defined[lit >> 1])
      return "an output that uses an undefined variable";

  // -- variable K = M + 1 is the constant: false (literal 0), so literal 1
  // -- is true
  const int64_t K = int64_t(M) + 1;
  auto lit = [&](uint64_t l) -> int64_t {
    int64_t v = (l >> 1) == 0 ? K : int64_t(l >> 1);
    return (l & 1) ? -v : v;
  };
  std::ofstream out(cnf_path);
  if (!out)
    return "cannot write " + cnf_path;
  out << "p cnf " << K << " " << (1 + 3 * A + O) << "\n";
  out << -K << " 0\n";
  for (auto &g : gates) {
    int64_t x = lit(g[0]), a = lit(g[1]), b = lit(g[2]);
    out << -x << " " << a << " 0\n";
    out << -x << " " << b << " 0\n";
    out << x << " " << -a << " " << -b << " 0\n";
  }
  for (uint64_t o : outs)
    out << lit(o) << " 0\n";
  out.close();
  if (!out)
    return "cannot write " + cnf_path;
  ands = A;
  outputs = O;
  return "";
}

} // namespace bitblast
} // namespace seahorn
