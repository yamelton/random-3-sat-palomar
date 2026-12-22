module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import Direct.Insertion
import all Direct.Insertion
@[expose] public section


/-! Extend the one-sign estimate to the site by convexity of the square. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

theorem forward {r : ℝ} (hr : 0 ≤ r) (ν : Survey) (a : ℝ≥0) (k : ℕ) :
    poissonPMFReal a 1 * (inserted r ν k - response r (moment ν) k) ≤
      response (r+2*a/3) (moment ν) k - response r (moment ν) k := by
  have h₀ : Mean (signs ν (rate r)) (base k) (response r (moment ν) k) :=
    sign_mean hr ν k
  have h₁ : Mean (signs ν (rate r)) (fun b => ∫ w, single k (b,w) ∂warnings ν)
      (inserted r ν k) :=
    ⟨(single_mean r ν k).integrable.integral_prod_left,
      (integral_prod _ (single_mean r ν k).integrable).symm.trans (single_mean r ν k).eq⟩
  have h₂ : Mean (signs ν (rate r)) (fun b => ∫ d, lift k b d ∂signs ν a)
      (response (r+2*a/3) (moment ν) k) :=
    ⟨(extra_mean hr ν a k).integrable.integral_prod_left,
      (integral_prod _ (extra_mean hr ν a k).integrable).symm.trans (extra_mean hr ν a k).eq⟩
  exact ((h₁.sub h₀).scale (poissonPMFReal a 1)).mono (h₂.sub h₀) (one_warning ν a k)

theorem site_step {r : ℝ} (hr : 0 ≤ r) (ν : Survey) (a : ℝ≥0) (k : ℕ) :
    let b := response r (moment ν) k
    b^2 + 2 * poissonPMFReal a 1 * (inserted r ν k * b - b^2) ≤
      response (r+2*a/3) (moment ν) k ^ 2 := by
  dsimp only
  have hp := (sign_mean hr ν k).nonneg fun x => pow_nonneg (sub_nonneg.mpr x.2.2) _
  linarith only [mul_le_mul_of_nonneg_right (forward hr ν a k) hp,
    sq_nonneg (response (r+2*a/3) (moment ν) k - response r (moment ν) k)]

end Random3SAT.Direct
