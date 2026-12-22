module
public import ThreeSat.Upper.Bound
import all ThreeSat.Upper.Bound
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
@[expose] public section


/-!
Interface to the published definitions of the SP update and score. This file
does not use a numerical certificate, a convergence theorem, or the choice of
a fixed point. It works for every input with finite inverse moment.
-/

open SurveyPropagation ThreeSat.Upper MeasureTheory OAI.FixedClauseThreshold
open scoped NNReal
noncomputable section

namespace ThreeSat.Link

theorem warning_eq (μ : Law) (i : ℕ) :
    warningPower (productLaw 2 (by decide) μ) i =
      gapMoment (moments (μ : Measure Message)) i := by
  let w := productLaw 2 (by decide) μ
  have hi (j : ℕ) : Integrable (fun p : Message => (p : ℝ)^j) (w : Measure Message) :=
    integrable_monomial _ _
  have he := integral_row (μ := (w : Measure Message))
    (f := fun p j => (p : ℝ)^j) hi i
  simp_rw [row_pow] at he
  change _ = row i (moment w) at he
  change (∫ p : Message, (1-(p : ℝ))^i ∂(w : Measure Message)) =
    row i (fun j => (moment μ j)^2)
  rw [he]
  congr 1
  funext j
  exact productLaw_moment _ _ _ _

theorem complement_eq (r : ℝ≥0) (μ : Law) (i : ℕ) :
    moment (complementLaw (countRate 3 r) (productLaw 2 (by decide) μ)) i =
      response r (moments (μ : Measure Message)) i := by
  unfold complementLaw
  rw [factor_complement_polynomial]
  unfold response row signedChoose
  apply Finset.sum_congr rfl
  intro j _
  rw [factor_power, warning_eq, signMoment]
  simp [countRate]

def clauseCost (μ : Law) :=
  ∫ u, logCost u ∂(productLaw 3 (by decide) μ : Measure Message)

def rootCost (r : ℝ≥0) (μ : Law) :=
  ∫ ab : Factor × Factor, siteCost ab.1 ab.2
    ∂(fields 3 (by decide) r μ : Measure (Factor × Factor))

theorem clause_expansion (μ : Law) (hi : finiteInverse μ) :
    HasSum (fun j : ℕ => (moments (μ : Measure Message) (j+1))^3 / (j+1)) (clauseCost μ) := by
  apply (clause_series 3 (by decide) μ hi).congr_fun
  intro j
  simp only [slopeTerm, Nat.cast_add, Nat.cast_one]
  rfl

theorem root_expansion (r : ℝ≥0) (μ : Law) (hi : finiteInverse μ) :
    HasSum (fun j : ℕ => (response r (moments (μ : Measure Message)) (j+1))^2 / (j+1))
      (rootCost r μ) := by
  have h := site_series (countRate 3 r) (productLaw 2 (by decide) μ)
    (finiteInverse_productLaw _ _ _ hi)
  simp_rw [complement_eq, Nat.cast_add, Nat.cast_one] at h
  exact h

theorem score_eq (r : ℝ≥0) (μ : Law) :
    score 3 (by decide) r μ = rootCost r μ - 2*r*clauseCost μ := by
  unfold score
  rw [show (3 : ℕ)-1 = 2 by decide, Nat.cast_ofNat]
  rfl

/-- Subcritical densities cannot have a positive SP trial score. -/
theorem subcritical_score_nonpos {r : ℝ≥0} (hr : (r : ℝ) < limitingCenter 3)
    (μ : Law) (hi : finiteInverse μ) : score 3 (by decide) r μ ≤ 0 := by
  rw [score_eq]
  exact sub_nonpos.mpr (moment_bound (μ : Measure Message) hr
    (clause_expansion μ hi) (root_expansion r μ hi))

theorem upper_of_positive_score {r : ℝ≥0} (μ : Law) (hi : finiteInverse μ)
    (h : 0 < score 3 (by decide) r μ) : limitingCenter 3 ≤ r := by
  by_contra! hlt
  exact h.not_ge (subcritical_score_nonpos hlt μ hi)

end ThreeSat.Link
