module
public import Mathlib

/-! Mathlib 4.35 includes the Poisson measure lemmas previously backported here. -/

@[expose] public section
open scoped NNReal
namespace ProbabilityTheory

/-- The probability of a Poisson count, expressed as a real number. -/
noncomputable def poissonPMFReal (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-r) * r ^ n / n.factorial

lemma poissonPMFRealSum (r : ℝ≥0) : HasSum (fun n => poissonPMFReal r n) 1 :=
  hasSum_one_poissonMeasure r

lemma poissonPMFReal_nonneg {r : ℝ≥0} {n : ℕ} : 0 ≤ poissonPMFReal r n := by
  unfold poissonPMFReal
  positivity

end ProbabilityTheory
