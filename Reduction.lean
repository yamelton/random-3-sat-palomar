module
public import Manuscript
import all Manuscript
public meta import Manuscript
public import Isolate
import all Isolate
public meta import Isolate
@[expose] public section


/-!
Expose the exact finite hypotheses needed for the full claim. The generated
declarations are checked as usual by Lean's kernel.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd do
  Lean.Elab.Command.liftCoreM <| Isolate.isolate `Random3SAT.paper
    `Random3SAT.Checks `Random3SAT.verified `Random3SAT.paper_reduction
    `Random3SAT.checker `Random3SAT.checker_iff

namespace Random3SAT

theorem full_reduction (h : Checks) : Claim ∧ InformationGap ∧ Characterization :=
  let p := paper_reduction h
  ⟨p.1,p.2.1,p.2.2.1⟩

theorem reduction (h : Checks) : Claim := (full_reduction h).1

theorem sufficient (h : Checks) : Claim := reduction h

/-- The reduction from one closed Boolean computation. -/
theorem of_check (h : checker = true) : Claim :=
  sufficient (checker_iff.mp h)

theorem exponential_of_check (h : checker = true) (r : ℝ) (hr : Prediction r) :
    ExponentialTransition r :=
  exponential_of_threshold (((of_check h).2.1 r).mp hr)

theorem complete_of_check (h : checker = true) : Claim ∧ InformationGap ∧ Characterization :=
  full_reduction (checker_iff.mp h)

theorem paper_of_check (h : checker = true) : Paper := paper_reduction (checker_iff.mp h)

theorem global_of_check (h : checker = true) : GlobalZeros :=
  (paper_of_check h).2.2.2.2.2.1

theorem trial_set_of_check (h : checker = true) (c : ℝ) (hc : Threshold c) :
    {d | TrialZero d} = Set.Ici c :=
  trial_set_of_first (((global_of_check h c).2.2).mp hc)

theorem variational_of_check (h : checker = true) (r : ℝ) (hr : Prediction r) :
    Variational r := ((paper_of_check h).2.2.2.2.2.2 r hr).2.2.2.1

theorem finite_of_check (h : checker = true) (r : ℝ) (hr : Prediction r) :
    FiniteTests r := ((paper_of_check h).2.2.2.2.2.2 r hr).2.2.2.2.1

theorem check_passes : checker = true := checker_iff.mpr verified

theorem recombined : Claim := of_check check_passes
theorem paper_recombined : Paper := paper_of_check check_passes
theorem all_recombined : Claim ∧ InformationGap ∧ Characterization :=
  complete_of_check check_passes

end Random3SAT

#print axioms Random3SAT.trial_set_of_check
#print axioms Random3SAT.paper_reduction
#print axioms Random3SAT.paper_of_check
#print axioms Random3SAT.paper_recombined
#print axioms Random3SAT.full_reduction
#print axioms Random3SAT.complete_of_check
#print axioms Random3SAT.all_recombined
#print axioms Random3SAT.Checks
#print axioms Random3SAT.reduction
#print axioms Random3SAT.sufficient
#print axioms Random3SAT.checker
#print axioms Random3SAT.checker_iff
#print axioms Random3SAT.of_check
#print axioms Random3SAT.check_passes
#print axioms Random3SAT.verified
#print axioms Random3SAT.recombined
