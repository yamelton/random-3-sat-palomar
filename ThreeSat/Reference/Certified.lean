module
public import CertifiedDecision
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
@[expose] public section


/-! Verification of the 38 columns and the 62-step Poisson propagation.
Both compressed rules are tested against the same accumulated state. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


theorem checked_marks : checkMarks atoms := by record_decision
theorem checked_sites : checkSites nodes := by record_decision
theorem checked_shift : method.translates := by record_decision
theorem checked_base : checkBase atoms nodes transfers := by record_decision

theorem plan_models : plan.Models (act atoms) :=
  models checked_marks checked_sites checked_shift checked_base

def verifyRun (A : Plan) (n : ℕ) (Q R : Rule) : Bool :=
  let s := A.run n
  let e := s.budget + roundUp (2*A.scale*7^n) n.factorial
  let P := A.grid.rule s.acc
  check A.grid.den 66 64 (10^21-e) P Q && check A.grid.den 66 64 (10^30-e) P R

theorem checked_run : verifyRun plan 62 fine coarse := by record_decision

theorem both_pass : plan.finalCheck 62 fine (10^21) ∧ plan.finalCheck 62 coarse (10^30) := by
  have h := checked_run
  simp only [verifyRun, Bool.and_eq_true] at h
  exact h

theorem fine_pass : plan.finalCheck 62 fine (10^21) := both_pass.1
theorem coarse_pass : plan.finalCheck 62 coarse (10^30) := both_pass.2

end ThreeSat.Reference
