// SPDX-FileCopyrightText: 2026 The SeaHorn Authors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

#include "llvm/Analysis/LazyValueInfo.h"
#include "llvm/Analysis/PostDominators.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Pass.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <chrono>
#include <iterator>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>

#include "seahorn/Analysis/CanFail.hh"
#include "seahorn/Analysis/ControlDependenceAnalysis.hh"
#include "seahorn/Analysis/GateAnalysis.hh"
#include "seahorn/BitblastFiles.hh"
#include "seahorn/Bmc.hh"
#include "seahorn/BvOpSem.hh"
#include "seahorn/BvOpSem2.hh"
#include "seahorn/CallUtils.hh"
#include "seahorn/CexExeGenerator.hh"
#include "seahorn/CexHarness.hh"
#include "seahorn/DfCoiAnalysis.hh"
#include "seahorn/PathBmc.hh"
#include "seahorn/SeaNewPmAnalyses.hh"
#include "seahorn/SeaNewPmPasses.hh"
#include "seahorn/SolverBmc.hh"
#include "seahorn/Support/SeaDebug.h"
#include "seahorn/Support/SeaLog.hh"
#include "seahorn/Support/Stats.hh"
#include "seahorn/Transforms/Utils/NameValues.hh"
#include "seahorn/config.h"

#include "seadsa/ShadowMem.hh"

namespace seahorn {
// defined in HornCex.cc
extern std::string HornCexFile;
} // namespace seahorn

// XXX temporary debugging aid
static llvm::cl::opt<bool> HornBv2("horn-bv2",
                                   llvm::cl::desc("Use bv2 semantics"),
                                   llvm::cl::init(false), llvm::cl::Hidden);

static llvm::cl::opt<bool> HornGSA("horn-gsa",
                                   llvm::cl::desc("Use Gated SSA for bmc"),
                                   llvm::cl::init(false), llvm::cl::Hidden);

static llvm::cl::opt<bool>
    ComputeCoi("horn-bmc-coi", llvm::cl::desc("Compute DataFlow-based COI"),
               llvm::cl::init(false), llvm::cl::Hidden);

static llvm::cl::opt<bool>
    BmcCexGen("horn-bmc-cexgen",
              llvm::cl::desc("Use new CexExeGenerator for bmc"),
              llvm::cl::init(false), llvm::cl::Hidden);

enum class BmcSolverKind { Z3, SMT_Z3, SMT_YICES2, SMT_BITWUZLA };

static llvm::cl::opt<BmcSolverKind> BmcSolver(
    "horn-bmc-solver",
    llvm::cl::desc("SMT Solver to use for Solver BMC engine"),
    llvm::cl::values(
        clEnumValN(BmcSolverKind::Z3, "z3", "Use Z3 directly"),
        clEnumValN(BmcSolverKind::SMT_Z3, "smt-z3", "Use Z3 interface"),
        clEnumValN(BmcSolverKind::SMT_YICES2, "smt-y2", "Use Yices2 interface"),
        clEnumValN(BmcSolverKind::SMT_BITWUZLA, "smt-bw",
                   "Use Bitwuzla interface")),
    llvm::cl::init(BmcSolverKind::Z3), llvm::cl::Hidden);

static llvm::cl::opt<unsigned> BmcSolverTimeout(
    "horn-bmc-solver-timeout",
    llvm::cl::desc("Time limit (sec) for each check of the Solver BMC engine "
                   "(--horn-bmc-solver=smt-*); a check that runs out answers "
                   "unknown. 0: no limit"),
    llvm::cl::init(0u), llvm::cl::Hidden);

static llvm::cl::opt<std::string> BmcCheckCore(
    "horn-bmc-check-core",
    llvm::cl::desc("Testing: with --log=bmc_core and --horn-bmc-solver=smt-*, "
                   "Z3 checks each unsat core alone and a line is appended "
                   "to FILE: CORE-UNSAT, CORE-SAT or CORE-UNKNOWN, then 'K "
                   "of N T ms' (constraints of the core, distinct ones of the "
                   "formula; the "
                   "time to get the core); or 'NO-CORE T ms' and the "
                   "reason"),
    llvm::cl::value_desc("FILE"), llvm::cl::init(""), llvm::cl::Hidden);

static llvm::cl::opt<unsigned> BmcCoreTimeout(
    "horn-bmc-core-timeout",
    llvm::cl::desc("Time limit (sec) for each check that gives an unsat core "
                   "with --log=bmc_core and --horn-bmc-solver=smt-* (the "
                   "check with cores on, and the check of the core alone); "
                   "with --horn-bmc-solver-timeout, the smaller limit applies. "
                   "A check that runs out gives no core; the answer stays. "
                   "0: no limit of its own"),
    llvm::cl::init(60u), llvm::cl::Hidden);

static llvm::cl::opt<std::string> BmcCheckItp(
    "horn-bmc-check-itp",
    llvm::cl::desc("Testing: with --log=bmc_itp and --horn-bmc-solver=smt-*, "
                   "Z3 checks each interpolant on its full partition (A -> I, "
                   "I & B unsat, and I before & increment -> I) and that it "
                   "uses only constants of both sides, and a line is "
                   "appended to FILE: 'ITP-OK N T ms' (interpolants; the time "
                   "to get them), 'ITP-BAD J what' or 'ITP-UNKNOWN J what' "
                   "(the first one found), or 'NO-ITP T ms' and the reason"),
    llvm::cl::value_desc("FILE"), llvm::cl::init(""), llvm::cl::Hidden);

static llvm::cl::opt<unsigned> BmcItpTimeout(
    "horn-bmc-itp-timeout",
    llvm::cl::desc("Time limit (sec) for each check that gives or confirms "
                   "interpolants with --log=bmc_itp and "
                   "--horn-bmc-solver=smt-* (the check with interpolants on, "
                   "and each confirmation); with --horn-bmc-solver-timeout, "
                   "the smaller limit applies. A check that runs out gives "
                   "no interpolants; the answer stays. Bitwuzla does not look "
                   "at it while it interpolates. 0: no limit of its own"),
    llvm::cl::init(60u), llvm::cl::Hidden);

// -- plan 3.5: Bitwuzla's bit-blasted formula (SolverBmcEngine::
// -- writeBitblasted()), written by a second check after the answer
static llvm::cl::opt<std::string> BwWriteCnf(
    "horn-bw-write-cnf",
    llvm::cl::desc("With --horn-bmc-solver=smt-bw: after the answer, a second "
                   "Bitwuzla check (abstraction off) writes its bit-blasted "
                   "formula to FILE as DIMACS CNF. Kept only if it has the "
                   "formula's satisfiability: for Booleans and bit-vectors "
                   "only, always (the whole formula, even if the check runs "
                   "out of time); with arrays, functions or quantifiers, "
                   "only if that check answered sat or unsat. Otherwise a "
                   "warning says why, and no file is written"),
    llvm::cl::value_desc("FILE"), llvm::cl::init(""));

static llvm::cl::opt<std::string> BwWriteAiger(
    "horn-bw-write-aiger",
    llvm::cl::desc("As --horn-bw-write-cnf, as AIGER (one output per "
                   "assertion, all to be true; ASCII if FILE ends in .aag, "
                   "else binary; not .gz or .xz). Needs a Bitwuzla built "
                   "with AIGER (meson option aiger)"),
    llvm::cl::value_desc("FILE"), llvm::cl::init(""));

static llvm::cl::opt<std::string> BwCheckBitblast(
    "horn-bw-check-bitblast",
    llvm::cl::desc("Testing: with --horn-bmc-solver=smt-bw, the bit-blasted "
                   "formula is written (to temporary files, unless "
                   "--horn-bw-write-cnf/-aiger name them) and Z3 checks it, "
                   "appending two lines to FILE: 'CNF-OK V C exact|decided "
                   "ANSWER T ms' when Z3's answer on the CNF is the "
                   "formula's, else CNF-BAD or CNF-UNKNOWN, or 'NO-CNF T ms' "
                   "and the reason; the same with AIG- for the AIGER file "
                   "(read back as clauses)"),
    llvm::cl::value_desc("FILE"), llvm::cl::init(""), llvm::cl::Hidden);

static llvm::cl::opt<unsigned> BmcIncBound(
    "horn-bmc-inc-bound",
    llvm::cl::desc("Incremental BMC of a loop, up to K visits of its head (0, "
                   "the default: off). Use --horn-bmc --horn-bv2 with "
                   "--horn-bmc-solver=smt-bw or smt-z3, "
                   "on a function with at most one loop head (sea bpf-inc "
                   "keeps the loop): one solver, one bound at a time. unsat "
                   "means no failure within K visits, or none at all when "
                   "the head cannot be visited again (stderr says which)"),
    llvm::cl::value_desc("K"), llvm::cl::init(0));

static llvm::cl::opt<seahorn::SolverBmcEngine::IncMode> BmcIncMode(
    "horn-bmc-inc-mode",
    llvm::cl::desc("How --horn-bmc-inc-bound checks the path out of the loop"),
    llvm::cl::values(
        clEnumValN(seahorn::SolverBmcEngine::IncMode::Push, "push",
                   "push, add it, check, pop (default)"),
        clEnumValN(seahorn::SolverBmcEngine::IncMode::Assume, "assume",
                   "add it under a new literal, check with the literal "
                   "assumed (with smt-bw, this turns unsat cores on)")),
    llvm::cl::init(seahorn::SolverBmcEngine::IncMode::Push));

static llvm::cl::opt<std::string> BmcIncCheck(
    "horn-bmc-inc-check",
    llvm::cl::desc("Testing: with --horn-bmc-inc-bound, every bound is also "
                   "checked from scratch in a fresh engine; appends 'INC I "
                   "INCREMENTAL RESTARTED MS MS' per bound to FILE ('INC-DIFF "
                   "I' for conflicting sat/unsat answers; bound 0 is one fresh "
                   "check, so both columns are its answer), then 'INC-END "
                   "ANSWER BOUND complete|bounded'"),
    llvm::cl::value_desc("FILE"), llvm::cl::init(""), llvm::cl::Hidden);

namespace {
using namespace llvm;
using namespace seahorn;

class BmcPass : public llvm::ModulePass {
public:
  // Available BMC engines
  enum class BmcEngineKind { mono_bmc, path_bmc };

private:
  /// bmc engine type
  BmcEngineKind m_engine;
  /// output stream for encoded bmc problem
  raw_ostream *m_out;
  /// true if to run the solver, false if encode only
  bool m_solve;
  /// can-fail analysis
  CanFail *m_failure_analysis;

  GateAnalysis *m_gsa;

public:
  // analysis getters; wired from legacy getAnalysis (runOnModule) or from the
  // analysis managers (BmcPassNew)
  std::function<const CutPointGraph &(Function &)> m_cpgGetter;
  std::function<const llvm::TargetLibraryInfo &(Function &)> m_tliGetter;
  std::function<llvm::LazyValueInfo &(Function &)> m_lviGetter;
  std::function<GateAnalysis &(Function &)> m_gsaGetter;
  /// shadow-mem instrumentation for the new-PM route, where there is no pass
  /// object for Bv2OpSem to query; only the crab options need it
  seadsa::ShadowMem *m_shadowMem;

  static char ID;

  void setFailureAnalysis(CanFail *cf) { m_failure_analysis = cf; }

  BmcPass(BmcEngineKind engine = BmcEngineKind::mono_bmc,
          raw_ostream *out = nullptr, bool solve = true,
          seadsa::ShadowMem *shadowMem = nullptr)
      : llvm::ModulePass(ID), m_engine(engine), m_out(out), m_solve(solve),
        m_failure_analysis(nullptr), m_shadowMem(shadowMem) {}

  virtual bool runOnModule(Module &M) override {
    m_failure_analysis = getAnalysisIfAvailable<CanFail>();
    m_cpgGetter = [this](Function &F) -> const CutPointGraph & {
      return getAnalysis<CutPointGraph>(F);
    };
    m_tliGetter = [this](Function &F) -> const llvm::TargetLibraryInfo & {
      return getAnalysis<TargetLibraryInfoWrapperPass>().getTLI(F);
    };
    m_lviGetter = [this](Function &F) -> llvm::LazyValueInfo & {
      return getAnalysis<LazyValueInfoWrapperPass>(F).getLVI();
    };
    m_gsaGetter = [this](Function &F) -> GateAnalysis & {
      return getAnalysis<GateAnalysisPass>().getGateAnalysis(F);
    };
#ifdef HAVE_CLAM
    // -- processModule builds Bv2OpSem the same way on both routes (with no
    // -- pass object), so the crab options need the instrumentation here too
    m_shadowMem = &getAnalysis<seadsa::ShadowMemPass>().getShadowMem();
#endif
    return processModule(M);
  }

  /// shared by the legacy pass and BmcPassNew (getters already wired)
  bool processModule(Module &M) {
    LOG("bmc-pass", errs() << "Start BmcPass\n";);

    Function *main = M.getFunction("main");
    if (!main || main->isDeclaration()) {
      errs() << "WARNING: The program has no main() function.\n";
      errs() << "WARNING: Possibly all assertions have been "
             << "discharged by the front-end\n";
      errs() << "WARNING: Alternatively, use --entry ENTRY option to specify a"
             << "custom entry point\n";
      return false;
    }

    m_gsa = (HornGSA && m_gsaGetter) ? &m_gsaGetter(*main) : nullptr;

    return runOnFunction(*main);
  }

  void getAnalysisUsage(AnalysisUsage &AU) const override {
    AU.addRequired<TargetLibraryInfoWrapperPass>();
    AU.addRequired<seadsa::ShadowMemPass>();
    AU.addRequired<LazyValueInfoWrapperPass>();
    AU.addRequired<DominatorTreeWrapperPass>();

    AU.addRequired<CanFail>();
    AU.addRequired<NameValues>();
    AU.addRequired<TopologicalOrder>();
    AU.addRequired<CutPointGraph>();

    if (HornGSA)
      AU.addRequired<GateAnalysisPass>();

    AU.setPreservesAll();
  }

  bool runOnFunction(Function &F) {
    LOG("bmc-pass", errs() << "Starting BMC on " << F.getName() << "\n";);
    LOG("bmc.dumpf", errs() << F << "\n");
    if (m_failure_analysis) {
      bool canFail = false;
      if (!canFail) {
        // --- optimizer or ms can detect an error and make main
        //     unreachable. In that case, it will insert a call to
        //     seahorn.fail.
        Function *failureFn = F.getParent()->getFunction("seahorn.fail");
        for (auto &I : boost::make_iterator_range(inst_begin(F), inst_end(F))) {
          if (!isa<CallInst>(&I))
            continue;
          const auto *fn = getCalledFunction(cast<CallInst>(I));
          canFail |= (fn == failureFn);
        }
      }
      if (!canFail) {
        // --- we ask the can-fail analysis if the function can fail.
        canFail |= m_failure_analysis->canFail(&F);
      }

      if (!canFail) {
        errs() << "WARNING: no assertion was found ";
        errs() << "so either program does not have assertions or front-end "
                  "discharged them.\n";
        return false;
      }
    }

    const CutPointGraph &cpg = m_cpgGetter(F);
    const CutPoint &src = cpg.getCp(F.getEntryBlock());
    const CutPoint *dst = nullptr;

    // -- find return instruction. Assume it is unique
    for (auto &bb : F)
      if (llvm::isa<llvm::ReturnInst>(bb.getTerminator()) &&
          cpg.isCutPoint(bb)) {
        dst = &cpg.getCp(bb);
        break;
      }

    if (dst == nullptr) {
      if (BmcIncBound && m_solve) {
        WARN << "--horn-bmc-inc-bound: no return block in " << F.getName();
        outs() << "unknown\n";
        return false;
      }
      ERR << "Function " << F.getName()
          << " does not have a unique return block"
             "This is not expected during BMC. Aborting.";
      return false;
    }

    // -- plan 3.8: the loop heads are the cut points other than E and X
    SmallVector<const CutPoint *, 4> heads;
    for (const CutPoint &cp : cpg)
      if (&cp != &src && &cp != dst)
        heads.push_back(&cp);

    if (BmcIncBound > 0) {
      runIncrementalBmc(F, cpg, src, *dst, heads);
      return false;
    }

    if (!cpg.getEdge(src, *dst)) {
      ERR << "No direct entry-to-exit path in " << F.getName() << ". "
          << "Commonly caused by loops. Ensure the input to BMC is loop-free";

      LOG("cpg_bmc", cpg.print(llvm::errs(), F.getParent()));
      return false;
    }
    if (!heads.empty())
      WARN << F.getName() << " still has a loop (head "
           << heads.front()->bb().getName()
           << "): BMC checks only the paths that never reach it. Unroll and "
              "cut the loop first (sea bpf does), or use --horn-bmc-inc-bound";

    ExprFactory efac;

    if (m_engine == BmcEngineKind::mono_bmc) {
      std::unique_ptr<OperationalSemantics> sem = mkMonoSem(efac, F);
      if (BmcSolver == BmcSolverKind::Z3) {
        if (BmcSolverTimeout > 0)
          WARN << "--horn-bmc-solver-timeout is ignored by the direct z3 "
                  "engine; it applies to --horn-bmc-solver=smt-*";

        EZ3 zctx(efac);
        // XXX: uses OperationalSemantics but trace generation still depends on
        // LegacyOperationalSemantics
        BmcEngine bmc(*sem, zctx);

        bmc.addCutPoint(src);
        bmc.addCutPoint(*dst);
        LOG("bmc", errs() << "BMC from: " << src.bb().getName() << " to "
                          << dst->bb().getName() << "\n";);
        runBmcEngine(bmc, F);
      } else {

        // XXX: uses OperationalSemantics but trace generation still depends on
        // LegacyOperationalSemantics
        SolverKind solver_kind;
        if (!genericSolverKind(solver_kind)) {
          LOG("bmc", errs()
                         << "Unkown solver kind; use either Z3 or Yices2 \n";);
          Stats::stop("BMC");
          return false;
        }
        SolverBmcEngine bmc(*sem, solver_kind);
        applyTimeout(bmc);

        bmc.addCutPoint(src);
        bmc.addCutPoint(*dst);
        LOG("bmc", errs() << "BMC from: " << src.bb().getName() << " to "
                          << dst->bb().getName() << "\n";);
        runSolverBmcEngine(bmc, F);
      }
    } else if (m_engine == BmcEngineKind::path_bmc) {
      if (BmcSolverTimeout > 0)
        WARN << "--horn-bmc-solver-timeout applies to mono BMC; path BMC "
                "uses --horn-bmc-path-timeout";

      auto const &dl = F.getParent()->getDataLayout();
      std::unique_ptr<OperationalSemantics> sem =
          std::make_unique<BvOpSem>(efac, *this, dl, MEM);

      // Use ShadowMem to translate memory instructions to Crab arrays
      // preserving memory SSA form.
      auto &sm = getAnalysis<seadsa::ShadowMemPass>().getShadowMem();

      // XXX: use of legacy operational semantics
      auto &tli = getAnalysis<TargetLibraryInfoWrapperPass>();
      PathBmcEngine bmc(*sem, tli, sm);

      bmc.addCutPoint(src);
      bmc.addCutPoint(*dst);
      LOG("bmc", errs() << "Path BMC from: " << src.bb().getName() << " to "
                        << dst->bb().getName() << "\n";);
      runPathBmcEngine(bmc, F);
    }
    return false;
  }

  StringRef getPassName() const override { return "BmcPass"; }

  /// The opsem mono BMC uses (--horn-bv2 or not), with its cone of influence
  std::unique_ptr<OperationalSemantics> mkMonoSem(ExprFactory &efac,
                                                  Function &F) {
    std::unique_ptr<OperationalSemantics> sem;
    if (HornBv2) {
      auto bv2Sem =
          std::make_unique<Bv2OpSem>(efac, F.getParent()->getDataLayout(),
                                     m_failure_analysis, m_lviGetter, MEM);
#ifdef HAVE_CLAM
      // -- no pass object on this route, so hand the instrumentation over
      // -- explicitly; required by the --horn-bv2-crab-* options
      bv2Sem->setShadowMem(m_shadowMem);
#endif
      sem = std::move(bv2Sem);
    } else
      sem = std::make_unique<BvOpSem>(efac, F.getParent()->getDataLayout(),
                                      m_failure_analysis, MEM);

    if (ComputeCoi) {
      computeCoi(F, *sem);
    }
    return sem;
  }

  /// The generic engine's solver for --horn-bmc-solver=smt-*; false for the
  /// direct z3 engine
  static bool genericSolverKind(SolverKind &kind) {
    switch (BmcSolver) {
    case BmcSolverKind::SMT_Z3:
      kind = SolverKind::Z3;
      return true;
    case BmcSolverKind::SMT_YICES2:
      kind = SolverKind::YICES2;
      return true;
    case BmcSolverKind::SMT_BITWUZLA:
      kind = SolverKind::BITWUZLA;
      return true;
    default:
      return false;
    }
  }

  /// --horn-bmc-solver-timeout, per check
  static void applyTimeout(SolverBmcEngine &bmc, bool warn = true) {
    if (BmcSolverTimeout == 0)
      return;
    uint64_t ms = static_cast<uint64_t>(BmcSolverTimeout) * 1000;
    if (!bmc.setTimeout(static_cast<unsigned>(
            std::min<uint64_t>(ms, std::numeric_limits<unsigned>::max()))) &&
        warn)
      WARN << "this solver cannot limit its checks, so "
              "--horn-bmc-solver-timeout is ignored";
  }

  /// An opsem with an engine on it (the engine keeps a reference to it)
  struct IncEngine {
    std::unique_ptr<OperationalSemantics> sem;
    std::unique_ptr<SolverBmcEngine> bmc;
  };

  // VCGen executes the source of H->X, all its interior blocks and, for an
  // unreachable terminator, the target. Popping SMT assertions and restoring
  // the store cannot undo stack allocations or changes to tracking flags.
  // Only allow calls with known local effects on this speculative edge.
  static std::string unsafeExitBlock(const BasicBlock &bb) {
    for (const Instruction &inst : bb) {
      if (isa<AllocaInst>(inst))
        return "alloca on the loop exit can change the stack layout";
      const auto *call = dyn_cast<CallBase>(&inst);
      if (!call || isa<DbgInfoIntrinsic>(inst))
        continue;
      const Function *fn = getCalledFunction(*call);
      if (!fn || !fn->isDeclaration())
        return "indirect or non-inlined call on the loop exit";
      StringRef name = fn->getName();
      // Bv2OpSem's integer min/max handler only builds a comparison and ite.
      if (HornBv2 && isa<IntrinsicInst>(inst)) {
        auto id = fn->getIntrinsicID();
        if (id == Intrinsic::smin || id == Intrinsic::smax ||
            id == Intrinsic::umin || id == Intrinsic::umax)
          continue;
      }
      if (name.starts_with("verifier.assume") || name == "verifier.error" ||
          name == "seahorn.fail" || name.starts_with("shadow.mem."))
        continue;
      if (fn->arg_empty() &&
          (name.starts_with("nd") || name.starts_with("nondet.") ||
           name.ends_with("nondet") || name.starts_with("verifier.nondet") ||
           name.starts_with("__VERIFIER_nondet")))
        continue;
      return "unsupported call on the loop exit: " + name.str();
    }
    return {};
  }

  static void logNoIncrementalOutput(StringRef file, StringRef kind) {
    if (file.empty())
      return;
    std::error_code ec;
    raw_fd_ostream log(file, ec, sys::fs::OF_Append | sys::fs::OF_Text);
    if (ec) {
      ERR << "cannot open " << file << ": " << ec.message();
      return;
    }
    log << "NO-" << kind << " 0 ms incremental BMC has no single formula\n";
  }

  /// --horn-bmc-inc-bound=K (plan 3.8). Bound 0 (the edge E->X) is checked
  /// in a fresh engine, then bounds 1..K in one engine (solveIncremental).
  /// A sat is answered only if a fresh engine on E, H x i, X agrees; it
  /// prints the trace and harness. Prints the answer.
  void runIncrementalBmc(Function &F, const CutPointGraph &cpg,
                         const CutPoint &src, const CutPoint &dst,
                         const SmallVectorImpl<const CutPoint *> &heads) {
    using clock = std::chrono::steady_clock;
    auto since = [](clock::time_point t) {
      return static_cast<long>(
          std::chrono::duration_cast<std::chrono::milliseconds>(clock::now() -
                                                                t)
              .count());
    };
    if (!m_solve) {
      WARN << "--horn-bmc-inc-bound: SeaHorn stops before solving, so "
              "nothing is checked";
      return;
    }
    // Never let a counterexample overwrite a validation log or vice versa.
    const std::string *files[] = {
        &BmcIncCheck.getValue(), &BmcCheckCore.getValue(),
        &BmcCheckItp.getValue(), &BwCheckBitblast.getValue(), &HornCexFile};
    for (unsigned i = 0; i < std::size(files); ++i)
      for (unsigned j = 0; j < i; ++j)
        if (sameFile(*files[i], *files[j])) {
          WARN << "incremental BMC needs distinct output paths";
          outs() << "unknown\n";
          return;
        }
    logNoIncrementalOutput(BmcCheckCore, "CORE");
    logNoIncrementalOutput(BmcCheckItp, "ITP");
    logNoBitblast("incremental BMC has no single formula");
    std::unique_ptr<llvm::raw_fd_ostream> check;
    if (!BmcIncCheck.empty()) {
      std::error_code ec;
      check = std::make_unique<llvm::raw_fd_ostream>(
          BmcIncCheck, ec, llvm::sys::fs::OF_Append | llvm::sys::fs::OF_Text);
      if (ec) {
        ERR << "cannot open " << BmcIncCheck << ": " << ec.message();
        check.reset();
      }
    }
    auto finish = [&](SolverResult r, unsigned bound, bool complete) {
      outs() << answerText(r) << "\n";
      outs().flush();
      if (r == SolverResult::SAT)
        Stats::sset("Result", "FALSE");
      else if (r == SolverResult::UNSAT)
        Stats::sset("Result", "TRUE");
      if (check) {
        *check << "INC-END " << answerText(r) << " " << bound << " "
               << (complete ? "complete" : "bounded") << "\n";
        check->flush();
      }
    };
    auto refuse = [&](const std::string &why) {
      WARN << "--horn-bmc-inc-bound: " << why << ", so the answer is unknown";
      finish(SolverResult::UNKNOWN, 0, false);
    };

    if (m_engine != BmcEngineKind::mono_bmc)
      return refuse("path BMC is not supported");
    if (&src == &dst)
      return refuse("entry and return need distinct cut points");
    if (BmcSolver == BmcSolverKind::SMT_YICES2)
      return refuse("smt-y2 is not supported (use smt-z3 or smt-bw)");
    if (VCGen::onlyDataflow() || ComputeCoi)
      return refuse(
          "dataflow-only or COI filtering can omit branch conditions");
    SolverKind kind;
    if (!genericSolverKind(kind))
      return refuse("the direct z3 engine is not supported (use "
                    "--horn-bmc-solver=smt-z3 or smt-bw)");
    if (HornBv2 && Bv2OpSem::vacuityChecksOn())
      return refuse("opsem's vacuity checks (--horn-bv2-vacuity-check) keep "
                    "their own solver, which would see every bound's exit");
    if (heads.size() > 1)
      return refuse(std::to_string(heads.size()) +
                    " loop heads; only one loop is supported");
    bool extras = !BwWriteCnf.empty() || !BwWriteAiger.empty() ||
                  !BwCheckBitblast.empty();
    LOG("bmc_core", extras = true);
    LOG("bmc_itp", extras = true);
    if (extras)
      WARN << "--horn-bmc-inc-bound: no unsat core, interpolants or "
              "bit-blasted files (they need one formula)";

    const CutPoint *head = heads.empty() ? nullptr : heads.front();
    // A constant branch can reset the entire side condition, even if later
    // instructions grow it back to its previous length (Bv2OpSem::intraBr).
    for (const BasicBlock &bb : F) {
      const auto *br = dyn_cast<BranchInst>(bb.getTerminator());
      if (br && br->isConditional() && isa<Constant>(br->getCondition()))
        return refuse("constant branch can discard earlier constraints");
      for (const Instruction &inst : bb)
        if (const auto *cb = dyn_cast<CallBase>(&inst)) {
          const Function *fn = getCalledFunction(*cb);
          if (!isa<CallInst>(inst) || !fn || !fn->isDeclaration())
            return refuse("indirect or non-inlined call");
          if (isa<IntrinsicInst>(inst) &&
              (inst.getType()->isVectorTy() || inst.getType()->isIntegerTy(1)))
            return refuse("vector or i1 intrinsic");
        }
    }
    if (head) {
      // The legacy context's fork aliases the original store, so PHIs
      // from different latches can affect one another in VCGen.
      if (!HornBv2)
        return refuse("legacy opsem cannot isolate loop PHIs (use --horn-bv2)");
      if (const CpEdge *leave = cpg.getEdge(*head, dst)) {
        for (const BasicBlock &bb : *leave) {
          auto why = unsafeExitBlock(bb);
          if (!why.empty())
            return refuse(why);
        }
        if (isa<UnreachableInst>(dst.bb().getTerminator())) {
          auto why = unsafeExitBlock(dst.bb());
          if (!why.empty())
            return refuse(why);
        }
      }
    }
    ExprFactory efac;
    // -- the first engine warns if the solver cannot limit its checks
    bool warned = false;
    auto limit = [&](SolverBmcEngine &bmc) {
      applyTimeout(bmc, !warned);
      warned = true;
    };
    // -- a fresh engine on E, H x i, X, encoded; null if an edge is missing
    auto fresh = [&](unsigned i) {
      IncEngine e;
      SmallVector<const CutPoint *, 8> trace{&src};
      for (unsigned k = 0; k < i; ++k)
        trace.push_back(head);
      trace.push_back(&dst);
      for (size_t k = 0; k + 1 < trace.size(); ++k)
        if (!cpg.getEdge(*trace[k], *trace[k + 1]))
          return e;
      e.sem = mkMonoSem(efac, F);
      e.bmc = std::make_unique<SolverBmcEngine>(*e.sem, kind);
      limit(*e.bmc);
      for (const CutPoint *cp : trace)
        e.bmc->addCutPoint(*cp);
      e.bmc->encode();
      return e;
    };
    // -- prints the answer sat with the trace and harness of \p e
    auto answerSat = [&](IncEngine &e, unsigned bound) {
      errs() << "incremental BMC: sat at bound " << bound;
      if (head)
        errs() << " (the loop head visited " << bound << " times)";
      else
        errs() << " (no loop)";
      errs() << "\n";
      finish(SolverResult::SAT, bound, false);
      bool trace = false;
      LOG("cex", trace = true);
      if (trace || !HornCexFile.empty())
        printCex(*e.bmc, F, trace);
    };

    // -- bound 0
    auto t0 = clock::now();
    IncEngine zero = fresh(0);
    SolverResult r0 = zero.bmc ? zero.bmc->solve() : SolverResult::UNSAT;
    long ms0 = since(t0);
    if (check) {
      *check << "INC 0 " << answerText(r0) << " " << answerText(r0) << " "
             << ms0 << " " << ms0 << "\n";
      check->flush();
    }
    if (r0 == SolverResult::SAT)
      return answerSat(zero, 0);
    if (r0 != SolverResult::UNSAT) {
      errs() << "incremental BMC: unknown at bound 0\n";
      return finish(r0, 0, false);
    }
    if (!head || !cpg.getEdge(src, *head)) {
      errs() << "incremental BMC: unsat for every bound ("
             << (head ? "the loop head is never reached" : "no loop") << ")\n";
      return finish(SolverResult::UNSAT, 0, true);
    }
    if (!cpg.getEdge(*head, *head))
      return refuse("the loop has no path from its head back to it");
    // -- the engine before its opsem, which it refers to
    zero.bmc.reset();
    zero.sem.reset();

    // -- bounds 1..K in one engine
    IncEngine chain{mkMonoSem(efac, F), nullptr};
    chain.bmc = std::make_unique<SolverBmcEngine>(*chain.sem, kind);
    limit(*chain.bmc);
    chain.bmc->addCutPoint(src);
    chain.bmc->addCutPoint(*head);
    bool disagreed = false;
    auto onBound = [&](unsigned i, SolverResult r, long ms) {
      LOG("bmc", errs() << "bound " << i << ": " << answerText(r) << ", " << ms
                        << " ms\n");
      if (!check)
        return;
      auto t = clock::now();
      SolverResult again = SolverResult::UNSAT;
      {
        IncEngine e = fresh(i);
        if (e.bmc)
          again = e.bmc->solve();
      }
      long msAgain = since(t);
      *check << "INC " << i << " " << answerText(r) << " " << answerText(again)
             << " " << ms << " " << msAgain << "\n";
      if ((r == SolverResult::SAT && again == SolverResult::UNSAT) ||
          (r == SolverResult::UNSAT && again == SolverResult::SAT)) {
        *check << "INC-DIFF " << i << "\n";
        disagreed = true;
      }
      check->flush();
    };
    SolverBmcEngine::IncAnswer res =
        chain.bmc->solveIncremental(dst, BmcIncBound, BmcIncMode, onBound);
    chain.bmc.reset();
    chain.sem.reset();
    if (disagreed) {
      ERR << "incremental BMC disagreed with validation: a fresh check of "
             "that bound answered differently";
      return finish(SolverResult::UNKNOWN, res.bound, false);
    }

    if (res.answer == SolverResult::SAT) {
      // -- a fresh engine must agree before sat is answered
      IncEngine e = fresh(res.bound);
      SolverResult again = e.bmc ? e.bmc->solve() : SolverResult::UNSAT;
      if (again == SolverResult::SAT)
        return answerSat(e, res.bound);
      if (again == SolverResult::UNSAT) {
        ERR << "incremental BMC answered sat at bound " << res.bound
            << ", but a fresh check of that bound answered unsat";
      } else {
        WARN << "a fresh check of that bound answered unknown";
      }
      return finish(SolverResult::UNKNOWN, res.bound, false);
    }
    if (res.answer != SolverResult::UNSAT) {
      errs() << "incremental BMC: unknown at bound " << res.bound << "\n";
      return finish(SolverResult::UNKNOWN, res.bound, false);
    }
    if (res.complete) {
      errs() << "incremental BMC: unsat for every bound (the loop head "
                "cannot be visited "
             << res.unreachableVisit << " times)\n";
      return finish(SolverResult::UNSAT, res.bound, true);
    }
    errs() << "incremental BMC: unsat within " << res.bound
           << " visits of the loop head\n";
    finish(SolverResult::UNSAT, res.bound, false);
  }

  void computeCoi(Function &F, OperationalSemantics &sem) {
    DfCoiAnalysis dfCoi;

    auto computeDependence = [&](Function *f) {
      if (f) {
        for (auto *u : f->users()) {
          if (auto *CI = dyn_cast<CallInst>(u)) {
            if (CI->getCaller() != &F)
              continue;
            dfCoi.analyze(*CI);
          }
        }
      }
    };

    Module *m = F.getParent();
    assert(m);
    // -- compute dependence of the following `intrinsics`
    computeDependence(m->getFunction("verifier.assume"));
    computeDependence(m->getFunction("verifier.assume.not"));
    computeDependence(m->getFunction("sea.assert.if"));
    computeDependence(m->getFunction("verifier.assert.not"));
    computeDependence(m->getFunction("verifier.assert"));
    // add opsem control commands to filter
    computeDependence(m->getFunction("sea.tracking_on"));
    computeDependence(m->getFunction("sea.tracking_off"));

    // install dependence filter in operational semantics
    auto &filter = dfCoi.getCoi();
    sem.addToFilter(filter.begin(), filter.end());
  }

  void runBmcEngine(BmcEngine &bmc, Function &F) {
    Stats::resume("BMC");
    bmc.encode();

    Stats::uset("bmc.dag_sz", dagSize(bmc.getFormula()));
    Stats::uset("bmc.circ_sz", boolop::circSize(bmc.getFormula()));

    LOG("bmc.simplify",
        // --
        Expr vc = mknary<AND>(bmc.getFormula());
        Expr vc_simpl = z3_simplify(bmc.zctx(), vc);
        llvm::errs() << "VC:\n"
                     << z3_to_smtlib(bmc.zctx(), vc) << "\n~~~~\n"
                     << "Simplified VC:\n"
                     << z3_to_smtlib(bmc.zctx(), vc_simpl) << "\n");

    if (m_out)
      bmc.toSmtLib(*m_out);

    if (!m_solve) {
      LOG("bmc", errs() << "Stopping before solving\n";);
      warnNotSolved();
      Stats::stop("BMC");
      return;
    }

    Stats::resume("BMC.solve");
    auto res = bmc.solve();
    Stats::stop("BMC.solve");

    Stats::stop("BMC");

    if (res)
      outs() << "sat";
    else if (!res)
      outs() << "unsat";
    else
      outs() << "unknown";
    outs() << "\n";

    if (res)
      Stats::sset("Result", "FALSE");
    else if (!res)
      Stats::sset("Result", "TRUE");

    LOG(
        "bmc_z3stats", z3::stats stats = bmc.getStats();
        llvm::SmallString<1024> msg;
        llvm::raw_svector_ostream out(msg); for (unsigned i = 0;
                                                 i < stats.size(); ++i) {
          out << "Z3_STAT " << stats.key(i) << ": ";
          if (stats.is_uint(i)) {
            out << stats.uint_value(i);
          } else if (stats.is_double(i)) {
            out << stats.double_value(i);
          } else {
            // Fallback for any unexpected type, though Z3 typically uses uint
            // and double.
            out << "Unknown value type";
          }
          out << "\n";
        } errs() << out.str(););
    LOG(
        "bmc_core",
        // producing bmc core is expensive. Enable only if specifically
        // requested
        if (!res) {
          // -- (the answer first: the core can take long, plan 3.3)
          outs().flush();
          ExprVector core;
          bmc.unsatCore(core);
          printCore(core);
        });

    // -- plan 3.4: Z3 has no interpolants, so this engine gives none
    LOG(
        "bmc_itp", if (!res) {
          outs().flush();
          WARN << "no interpolants: the z3 engine gives none (use "
                  "--horn-bmc-solver=smt-bw)";
        });
    // -- plan 3.5: nor a bit-blasted formula
    if (!BwWriteCnf.empty() || !BwWriteAiger.empty() ||
        !BwCheckBitblast.empty()) {
      outs().flush();
      WARN << "no bit-blasted formula: only Bitwuzla bit-blasts "
              "(--horn-bmc-solver=smt-bw)";
      logNoBitblast("only Bitwuzla bit-blasts (--horn-bmc-solver=smt-bw)");
    }

    LOG("cex", {
      if (res) {
        errs() << "Analyzed Function:\n" << F << "\n";
        errs() << "Trace \n";
        ZBmcTraceTy trace(bmc.getTrace());
        trace.print(errs());
        // dump to harness file
        StringRef CexFileRef(HornCexFile);
        if (CexFileRef != "") {
          if (CexFileRef.ends_with(".ll") || CexFileRef.ends_with(".bc")) {
            auto const &tli = m_tliGetter(F);
            auto const &dl = F.getParent()->getDataLayout();
            if (BmcCexGen) {
              cexGen::CexExeGenerator<ZBmcTraceTy> cex(trace, dl, tli,
                                                       F.getContext());
              cex.saveCexModuleToFile(CexFileRef);
            } else {
              BmcTraceWrapper<ZBmcTraceTy> trace_wrapper(trace);
              dumpLLVMCex(trace_wrapper, CexFileRef, dl, tli, F.getContext());
            }
          } else {
            WARN << "The Bmc engine only generates harnesses in bitcode "
                    "format";
          }
        }
      }
    });
  }

  /// The most nodes a core constraint may have, counted as a tree, to be
  /// printed: Expr's printer writes shared subterms out each time, so a
  /// constraint with much sharing (e.g. a symbolic memset) prints in time
  /// and memory exponential in its DAG (opsem's
  /// memset.symbolic.unaligned.unsat.ll took over 3 GB in 5 s).
  static constexpr size_t MaxCorePrintNodes = 100000;

  /// Prints a core for --log=bmc_core, one constraint per line between
  /// CORE BEGIN and CORE END (both engines). A constraint too large to print
  /// as a tree gets a "(not printed: ...)" line in its place (plan 3.3).
  static void printCore(const ExprVector &core) {
    std::unordered_map<ENode *, size_t> size;
    errs() << "CORE BEGIN\n";
    for (auto c : core) {
      SolverBmcEngine::printBounded(errs(), c, MaxCorePrintNodes, size);
      errs() << "\n";
    }
    errs() << "CORE END\n";
  }

  /// --log=bmc_core after the generic engine answered unsat (plan 3.3):
  /// prints the core as the direct engine does, or warns why there is none
  /// (no CORE lines: an empty block would read as "nothing is needed"). The
  /// answer is flushed first: the core's checks can take long, and a run
  /// stopped in them must not lose it. With --horn-bmc-check-core, Z3 checks
  /// the core alone.
  void printSolverCore(SolverBmcEngine &bmc) {
    outs().flush();
    errs().flush();
    ExprVector core;
    auto started = std::chrono::steady_clock::now();
    uint64_t limit = static_cast<uint64_t>(BmcCoreTimeout) * 1000;
    std::string why =
        bmc.unsatCore(core, static_cast<unsigned>(std::min<uint64_t>(
                                limit, std::numeric_limits<unsigned>::max())));
    long ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                  std::chrono::steady_clock::now() - started)
                  .count();
    if (why.empty()) {
      printCore(core);
    } else {
      WARN << "no unsat core: " << why;
    }
    if (BmcCheckCore.empty())
      return;
    std::error_code ec;
    llvm::raw_fd_ostream log(BmcCheckCore, ec,
                             llvm::sys::fs::OF_Append | llvm::sys::fs::OF_Text);
    if (ec) {
      ERR << "cannot open " << BmcCheckCore << ": " << ec.message();
      return;
    }
    if (!why.empty()) {
      log << "NO-CORE " << ms << " ms " << why << "\n";
      return;
    }
    // -- a fresh Z3 solver: the core alone must be unsat
    solver::z3_solver_impl z3(bmc.efac());
    z3.set_timeout(60000);
    for (Expr e : core)
      z3.add(e);
    SolverResult r = z3.check();
    log << (r == SolverResult::UNSAT ? "CORE-UNSAT"
            : r == SolverResult::SAT ? "CORE-SAT"
                                     : "CORE-UNKNOWN")
        << " " << core.size() << " of "
        << ExprSet(bmc.getFormula().begin(), bmc.getFormula().end()).size()
        << " " << ms << " ms\n";
  }

  /// --log=bmc_itp after the generic engine answered unsat (plan 3.4):
  /// prints a sequence of interpolants, one per block boundary, between ITP
  /// BEGIN and ITP END, or warns why there is none. The answer is flushed
  /// first, as for cores. With --horn-bmc-check-itp, Z3 checks them.
  void printInterpolants(SolverBmcEngine &bmc) {
    outs().flush();
    errs().flush();
    std::vector<SolverBmcEngine::Interpolant> itps;
    auto started = std::chrono::steady_clock::now();
    uint64_t limit = static_cast<uint64_t>(BmcItpTimeout) * 1000;
    std::string why = bmc.interpolants(
        itps, static_cast<unsigned>(std::min<uint64_t>(
                  limit, std::numeric_limits<unsigned>::max())));
    long ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                  std::chrono::steady_clock::now() - started)
                  .count();
    if (why.empty()) {
      std::unordered_map<ENode *, size_t> size;
      errs() << "ITP BEGIN\n";
      for (const auto &i : itps) {
        errs() << "after " << i.after->getParent()->getName() << "@";
        // -- (an unnamed block prints as its number, e.g. %3)
        if (i.after->hasName())
          errs() << i.after->getName();
        else
          i.after->printAsOperand(errs(), false);
        errs() << ": ";
        SolverBmcEngine::printBounded(errs(), i.itp, MaxCorePrintNodes, size);
        errs() << "\n";
      }
      errs() << "ITP END\n";
      errs().flush();
    } else {
      WARN << "no interpolants: " << why;
    }
    if (BmcCheckItp.empty())
      return;
    std::error_code ec;
    llvm::raw_fd_ostream log(BmcCheckItp, ec,
                             llvm::sys::fs::OF_Append | llvm::sys::fs::OF_Text);
    if (ec) {
      ERR << "cannot open " << BmcCheckItp << ": " << ec.message();
      return;
    }
    if (!why.empty()) {
      log << "NO-ITP " << ms << " ms " << why << "\n";
      return;
    }
    ExprVector is;
    for (const auto &i : itps)
      is.push_back(i.itp);
    std::string v = SolverBmcEngine::checkInterpolantsWithZ3(
        bmc.itpIncrements(), is, 60000, bmc.efac());
    if (v == "OK")
      log << "ITP-OK " << itps.size() << " " << ms << " ms\n";
    else
      log << "ITP-" << v << "\n";
  }

  /// The formula's answer to check a bit-blasted file against: the main
  /// answer if it is sat or unsat, else Z3's on the side condition (60 s)
  static SolverResult expectedAnswer(SolverBmcEngine &bmc, SolverResult res) {
    if (res == SolverResult::SAT || res == SolverResult::UNSAT)
      return res;
    solver::z3_solver_impl z3(bmc.efac());
    z3.set_timeout(60000);
    for (Expr e : bmc.getFormula())
      z3.add(e);
    return z3.check();
  }

  static const char *answerText(SolverResult r) {
    return r == SolverResult::SAT     ? "sat"
           : r == SolverResult::UNSAT ? "unsat"
                                      : "unknown";
  }

  /// Plan 3.5 review: \p a and \p b, both given, name the same file
  static bool sameFile(const std::string &a, const std::string &b) {
    if (a.empty() || b.empty())
      return false;
    llvm::SmallString<256> x(a), y(b);
    llvm::sys::fs::make_absolute(x);
    llvm::sys::fs::make_absolute(y);
    llvm::sys::path::remove_dots(x, true);
    llvm::sys::path::remove_dots(y, true);
    if (x == y)
      return true;
    bool eq = false;
    return !llvm::sys::fs::equivalent(a, b, eq) && eq;
  }

  /// Plan 3.5 review: the check file gets its two lines when no bit-blasted
  /// formula is written at all (the z3 engine, path BMC), as for smt-bw
  static void logNoBitblast(const std::string &why) {
    if (BwCheckBitblast.empty())
      return;
    std::error_code ec;
    llvm::raw_fd_ostream log(BwCheckBitblast, ec,
                             llvm::sys::fs::OF_Append | llvm::sys::fs::OF_Text);
    if (ec) {
      ERR << "cannot open " << BwCheckBitblast << ": " << ec.message();
      return;
    }
    log << "NO-CNF 0 ms " << why << "\n";
    log << "NO-AIG 0 ms " << why << "\n";
  }

  /// The bit-blast options were given, but SeaHorn stops before solving
  static void warnNotSolved() {
    if (!BwWriteCnf.empty() || !BwWriteAiger.empty() ||
        !BwCheckBitblast.empty())
      WARN << "no bit-blasted formula: SeaHorn stops before solving";
  }

  /// Plan 3.5, --horn-bw-check-bitblast: Z3's verdict on DIMACS file
  /// \p cnf against \p expected: "OK", "BAD" or "UNKNOWN", and \p detail
  static std::string checkDimacs(const std::string &cnf, SolverResult expected,
                                 std::string &detail) {
    std::string err;
    SolverResult r = bitblast::z3CheckDimacs(cnf, 60000, err);
    if (!err.empty()) {
      detail = err;
      return "BAD";
    }
    detail = std::string("z3 says ") + answerText(r) + ", the formula is " +
             answerText(expected);
    if (r == SolverResult::UNKNOWN || expected == SolverResult::UNKNOWN)
      return "UNKNOWN";
    return r == expected ? "OK" : "BAD";
  }

  /// --horn-bw-write-cnf, --horn-bw-write-aiger and --horn-bw-check-bitblast
  /// after the generic engine's answer (plan 3.5): a second check writes the
  /// bit-blasted formula; it is checked, if asked for, and kept, or a
  /// warning says why not
  void writeBitblasted(SolverBmcEngine &bmc, SolverResult res) {
    outs().flush();
    errs().flush();
    if (sameFile(BwCheckBitblast, BwWriteCnf) ||
        sameFile(BwCheckBitblast, BwWriteAiger)) {
      ERR << "--horn-bw-check-bitblast names the file of --horn-bw-write-cnf "
             "or --horn-bw-write-aiger: no bit-blasted formula written";
      return;
    }
    std::string cnfRefused;
    if (StringRef(BwWriteCnf).ends_with(".gz") ||
        StringRef(BwWriteCnf).ends_with(".xz"))
      // -- Bitwuzla writes plain DIMACS whatever the name
      cnfRefused = "compressed CNF (.gz, .xz) is not supported: Bitwuzla "
                   "writes plain DIMACS";
    std::string aigName = BwWriteAiger;
    bool wantAig = !aigName.empty() || !BwCheckBitblast.empty();
    std::string aigRefused;
    if (sameFile(aigName, BwWriteCnf)) {
      aigRefused = "--horn-bw-write-aiger names the CNF's file";
      wantAig = false;
    } else if (StringRef(aigName).ends_with(".gz") ||
               StringRef(aigName).ends_with(".xz")) {
      // -- the aiger library compresses through a shell command made from
      // -- the name (aiger.c:1860-1877)
      aigRefused = "compressed AIGER (.gz, .xz) is not supported: name it "
                   ".aag or .aig";
      wantAig = false;
    }
    using AF = SolverBmcEngine::AigerFile;
    AF format = !wantAig                               ? AF::None
                : StringRef(aigName).ends_with(".aag") ? AF::Ascii
                                                       : AF::Binary;
    auto started = std::chrono::steady_clock::now();
    SolverBmcEngine::Bitblasted bb;
    bmc.writeBitblasted(format, bb);
    if (!aigRefused.empty())
      bb.aig_why = aigRefused;
    if (!cnfRefused.empty()) {
      bb.cnf_why = cnfRefused;
      bb.cnf_file.clear();
    }
    long ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                  std::chrono::steady_clock::now() - started)
                  .count();
    std::string kind = bb.exact ? "exact" : "decided";
    if (!BwCheckBitblast.empty()) {
      std::error_code ec;
      llvm::raw_fd_ostream log(BwCheckBitblast, ec,
                               llvm::sys::fs::OF_Append |
                                   llvm::sys::fs::OF_Text);
      if (ec) {
        ERR << "cannot open " << BwCheckBitblast << ": " << ec.message();
      } else {
        SolverResult expected = SolverResult::UNKNOWN;
        if (bb.cnf_why.empty() || bb.aig_why.empty())
          expected = expectedAnswer(bmc, res);
        if (!bb.cnf_why.empty()) {
          log << "NO-CNF " << ms << " ms " << bb.cnf_why << "\n";
        } else {
          std::string detail;
          std::string v = checkDimacs(bb.cnf_file, expected, detail);
          log << "CNF-" << v << " " << bb.vars << " " << bb.clauses << " "
              << kind << " " << answerText(expected) << " " << ms << " ms";
          if (v != "OK")
            log << ": " << detail;
          log << "\n";
        }
        if (!bb.aig_why.empty()) {
          log << "NO-AIG " << ms << " ms " << bb.aig_why << "\n";
        } else if (!bb.aig_file.empty()) {
          uint64_t ands = 0, outputs = 0;
          std::string cnf = bb.tmp("aig.cnf");
          std::string why =
              bitblast::aigerToDimacs(bb.aig_file, cnf, ands, outputs);
          std::string detail = "cannot read it: " + why;
          std::string v =
              why.empty() ? checkDimacs(cnf, expected, detail) : "BAD";
          log << "AIG-" << v << " " << ands << " " << outputs << " " << kind
              << " " << answerText(expected) << " " << ms << " ms";
          if (v != "OK")
            log << ": " << detail;
          log << "\n";
        }
      }
    }
    std::string why = bb.keep(BwWriteCnf, BwWriteAiger);
    if (!why.empty())
      ERR << why;
    auto what = [&]() {
      return bb.exact ? std::string("the whole formula")
                      : std::string("the last abstraction Bitwuzla solved, "
                                    "which answered ") +
                            answerText(bb.answer);
    };
    if (!BwWriteCnf.empty()) {
      if (bb.cnf_why.empty() && bb.cnf_file == BwWriteCnf)
        errs() << "bit-blasted: CNF in " << BwWriteCnf << ", " << bb.vars
               << " variables, " << bb.clauses << " clauses (" << what()
               << ")\n";
      else if (!bb.cnf_why.empty())
        WARN << "no CNF: " << bb.cnf_why;
    }
    if (!BwWriteAiger.empty()) {
      if (bb.aig_why.empty() && bb.aig_file == BwWriteAiger)
        errs() << "bit-blasted: AIGER in " << BwWriteAiger << " (" << what()
               << ")\n";
      else if (!bb.aig_why.empty())
        WARN << "no AIGER file: " << bb.aig_why;
    }
    errs().flush();
  }

  /// --log=cex after sat: the function, the trace, and the --cex harness
  void printCex(SolverBmcEngine &bmc, Function &F, bool printTrace = true) {
    SolverBmcTraceTy trace(bmc.getTrace());
    if (printTrace) {
      errs() << "Analyzed Function:\n" << F << "\n";
      errs() << "Trace \n";
      trace.print(errs());
    }
    StringRef CexFileRef(HornCexFile);
    if (CexFileRef != "") {
      if (CexFileRef.ends_with(".ll") || CexFileRef.ends_with(".bc")) {
        auto const &tli = m_tliGetter(F);
        auto const &dl = F.getParent()->getDataLayout();
        if (BmcCexGen) {
          cexGen::CexExeGenerator<SolverBmcTraceTy> cex(trace, dl, tli,
                                                        F.getContext());
          cex.saveCexModuleToFile(CexFileRef);
        } else {
          BmcTraceWrapper<SolverBmcTraceTy> trace_wrapper(trace);
          dumpLLVMCex(trace_wrapper, CexFileRef, dl, tli, F.getContext());
        }
      } else {
        WARN << "The Bmc engine only generates harnesses in bitcode "
                "format";
      }
    }
  }

  void runSolverBmcEngine(SolverBmcEngine &bmc, Function &F) {

    Stats::resume("BMC");
    bmc.encode();

    Stats::uset("bmc.dag_sz", dagSize(bmc.getFormula()));
    Stats::uset("bmc.circ_sz", boolop::circSize(bmc.getFormula()));

    if (m_out)
      bmc.toSmtLib(*m_out);

    if (!m_solve) {
      LOG("bmc", errs() << "Stopping before solving\n";);
      warnNotSolved();
      Stats::stop("BMC");
      return;
    }

    Stats::resume("BMC.solve");
    auto res = bmc.solve();
    Stats::stop("BMC.solve");

    Stats::stop("BMC");

    if (res == SolverResult::SAT)
      outs() << "sat";
    else if (res == SolverResult::UNSAT)
      outs() << "unsat";
    else
      outs() << "unknown";
    outs() << "\n";

    if (res == SolverResult::SAT)
      Stats::sset("Result", "FALSE");
    else if (res == SolverResult::UNSAT)
      Stats::sset("Result", "TRUE");

    // -- a second check, with cores on: only if asked for (plan 3.3)
    LOG("bmc_core", if (res == SolverResult::UNSAT) printSolverCore(bmc));
    // -- and one with interpolants on (plan 3.4)
    LOG("bmc_itp", if (res == SolverResult::UNSAT) printInterpolants(bmc));
    LOG("cex", if (res == SolverResult::SAT) printCex(bmc, F));

    // -- and one that writes the bit-blasted formula (plan 3.5), after the
    // -- counterexample: it can take longer than the main check (it rewrites
    // -- the files every round)
    if (!BwWriteCnf.empty() || !BwWriteAiger.empty() ||
        !BwCheckBitblast.empty())
      writeBitblasted(bmc, res);
  }

  void runPathBmcEngine(PathBmcEngine &bmc, Function &F) {
    Stats::resume("BMC");
    if (!BwWriteCnf.empty() || !BwWriteAiger.empty() ||
        !BwCheckBitblast.empty()) {
      WARN << "no bit-blasted formula: path BMC does not write one";
      logNoBitblast("path BMC does not write one");
    }

    if (!m_solve) {
      LOG("bmc", errs() << "Stopping before solving\n";);
      Stats::stop("BMC");
      return;
    }

    auto res = bmc.solve();
    Stats::stop("BMC");

    if (res == SolverResult::SAT)
      outs() << "sat";
    else if (res == SolverResult::UNSAT)
      outs() << "unsat";
    else
      outs() << "unknown";
    outs() << "\n";

    if (res == SolverResult::SAT)
      Stats::sset("Result", "FALSE");
    else if (res == SolverResult::UNSAT)
      Stats::sset("Result", "TRUE");

    LOG(
        "cex", if (res == SolverResult::SAT) {
          errs() << "Analyzed Function:\n" << F << "\n";
          PathBmcTrace trace(bmc.getTrace());
          errs() << "Trace \n";
          trace.print(errs());
        });

    // TODO: generate a harness from PathBmcTrace
  }
};

char BmcPass::ID = 0;
} // namespace
namespace seahorn {
bool incrementalBmcEnabled() { return BmcIncBound > 0; }

llvm::PreservedAnalyses BmcPassNew::run(llvm::Module &M,
                                        llvm::ModuleAnalysisManager &MAM) {
  auto &FAM =
      MAM.getResult<llvm::FunctionAnalysisManagerModuleProxy>(M).getManager();
  // -- the sink was filled when ShadowMemNewPmPass ran earlier in the pipeline
  seadsa::ShadowMem *shadowMem =
      m_shadowMemSink ? m_shadowMemSink->get() : nullptr;
  BmcPass P(BmcPass::BmcEngineKind::mono_bmc, m_out, m_solve, shadowMem);
  P.setFailureAnalysis(MAM.getResult<CanFailAnalysis>(M).get());
  P.m_cpgGetter = [&FAM](Function &F) -> const CutPointGraph & {
    return *FAM.getResult<CutPointGraphAnalysis>(F);
  };
  P.m_tliGetter = [&FAM](Function &F) -> const llvm::TargetLibraryInfo & {
    return FAM.getResult<llvm::TargetLibraryAnalysis>(F);
  };
  P.m_lviGetter = [&FAM](Function &F) -> llvm::LazyValueInfo & {
    return FAM.getResult<llvm::LazyValueAnalysis>(F);
  };
  P.m_gsaGetter = [&MAM, &M](Function &F) -> GateAnalysis & {
    return MAM.getResult<GateAnalysisWrapper>(M)->getGateAnalysis(F);
  };
  P.processModule(M);
  return llvm::PreservedAnalyses::all();
}

Pass *createBmcPass(raw_ostream *out, bool solve) {
  return new BmcPass(BmcPass::BmcEngineKind::mono_bmc, out, solve);
}
Pass *createPathBmcPass(raw_ostream *out, bool solve) {
  return new BmcPass(BmcPass::BmcEngineKind::path_bmc, out, solve);
}

} // namespace seahorn

static llvm::RegisterPass<BmcPass> X("bmc-pass", "Run BMC engine");
