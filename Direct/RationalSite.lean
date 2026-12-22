module
public import Direct.Grid
import all Direct.Grid
@[expose] public section


/-! A rational lower bound on each finite site sum and its limit.
The positive part ensures that squaring preserves the lower bound. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

def siteSum (c : ℝ) (H : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range H, (max 0 (response c b (j+1)))^2 / (j+1)

theorem siteSum_limit {f : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (b i))) (c : ℝ) (H : ℕ) :
    Tendsto (fun n => siteSum c H (f n)) atTop (𝓝 (siteSum c H b)) := by
  apply tendsto_finset_sum
  intro j _
  exact ((tendsto_const_nhds.max
    (ThreeSat.Upper.response_limit h c (j+1))).pow 2).div_const _

namespace Grid
variable (G : Grid) {c : ℚ}

theorem arg_eq (c : ℚ) (j : ℕ) :
    (↑(3*c/2*(G.gap j - 1)) : ℝ) = 3*(c:ℝ)/2*(gapMoment G.M j - 1) := by
  push_cast
  rw [gap_cast]

theorem term_bound (hv : G.valid) (hc : 0 ≤ c) (n i j : ℕ) :
    (term (coeff i j) (3*c/2*(G.gap j - 1)) n : ℝ) ≤
      signedChoose i j * signMoment c (gapMoment G.M) j := by
  have h : (↑(3*c/2*(G.gap j - 1)) : ℝ) ≤ 0 := by
    push_cast
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (G.gap_le hv j))
  exact (term_le _ _ h n).trans_eq (by rw [arg_eq,coeff_cast,signMoment])

theorem field_bound (hv : G.valid) (hc : 0 ≤ c) (n i : ℕ) :
    (G.field c n i:ℝ) ∈ Icc 0 (max 0 (response c G.M i)) := by
  rw [field,Rat.cast_max,Rat.cast_zero,Rat.cast_sum]
  exact ⟨le_max_left _ _,max_le_max le_rfl (sum_le_sum fun j _ => G.term_bound hv hc n i j)⟩

theorem site_bound (hv : G.valid) (hc : 0 ≤ c) (H n : ℕ) :
    (G.site c H n:ℝ) ≤ siteSum c H G.M := by
  rw [site,Rat.cast_sum]
  apply sum_le_sum
  intro j _
  push_cast
  have h := G.field_bound hv hc n (j+1)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 _) (by positivity)

theorem field_limit (c : ℚ) (i : ℕ) :
    Tendsto (fun n => (G.field c n i:ℝ)) atTop (𝓝 (max 0 (response c G.M i))) := by
  simp only [field,Rat.cast_max,Rat.cast_zero,Rat.cast_sum]
  apply tendsto_const_nhds.max
  apply tendsto_finset_sum
  intro j _
  have h := term_limit (coeff i j) (3*c/2*(G.gap j - 1))
  rwa [coeff_cast, arg_eq] at h

theorem site_limit (c : ℚ) (H : ℕ) :
    Tendsto (fun n => (G.site c H n:ℝ)) atTop (𝓝 (siteSum c H G.M)) := by
  unfold site
  push_cast
  apply tendsto_finset_sum
  intro j _
  exact ((G.field_limit c (j+1)).pow 2).div_const _

end Grid

end Random3SAT.RationalTest
