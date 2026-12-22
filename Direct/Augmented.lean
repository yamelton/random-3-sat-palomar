module
public import Direct.Identity
import all Direct.Identity
public import Direct.Moment
import all Direct.Moment
@[expose] public section


/-! A second calculation of the same logarithm by independent signs. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

theorem enlarged_mean {r : ℝ} (hr : 0 ≤ r) (ν : Survey) (k : ℕ) :
    Mean (augmented r ν) (fun p => enlarged p ^ k)
      (inserted r ν k * response r (moment ν) k) := by
  have h₁ : Mean (signs ν (rate r)) (fun b => ∫ w, single k (b,w) ∂warnings ν)
      (inserted r ν k) :=
    ⟨(single_mean r ν k).integrable.integral_prod_left,
      (integral_prod _ (single_mean r ν k).integrable).symm.trans (single_mean r ν k).eq⟩
  have h₂ := h₁.prod (sign_mean hr ν k)
  have hi : Integrable (fun p => enlarged p ^ k) ((sides r ν).prod (warnings ν)) :=
    bounded' (by unfold enlarged; fun_prop) (b:=1) fun p =>
      ⟨pow_nonneg (enlarged_range p).1 _,pow_le_one₀ (enlarged_range p).1
        (enlarged_range p).2.le⟩
  refine ⟨hi,?_⟩
  rw [augmented,← h₂.eq,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with p
  simp only [enlarged,mul_pow,integral_mul_const]
  rfl

theorem enlarged_series {r : ℝ} (hr : 0 ≤ r) {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message)) (hz : Zero r ν) :
    HasSum (fun j : ℕ => inserted r ν (j+1) * response r (moment ν) (j+1) / (j+1:ℝ))
      (2*r*cost ν + cost ν) :=
  log_series (μ:=augmented r ν) (f:=enlarged)
    (a:=fun k => inserted r ν k * response r (moment ν) k)
    enlarged_range (enlarged_mean hr ν) (enlarged_log hf hz)

end Random3SAT.Direct
