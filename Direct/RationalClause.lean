module
public import Direct.Grid
import all Direct.Grid
@[expose] public section


/-! A grid has a geometric moment bound. This controls the entire tail
of the clause cost using only the grid size and the truncation order. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

namespace Grid
variable (G : Grid)

def top : ℝ := (G.k:ℝ)/(G.k+1)

theorem top_nn : 0 ≤ G.top := by unfold top; positivity

theorem top_lt : G.top < 1 := by
  rw [top,div_lt_one (by positivity)]
  exact lt_add_one _

theorem x_le (hv : G.valid) (i) : (G.data hv).x i ≤ G.top := by
  cases i with
  | none => exact G.top_nn
  | some i =>
    change ThreeSat.Upper.point G.k i ≤ G.top
    unfold ThreeSat.Upper.point top
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.2) (by positivity)

theorem M_shift (hv : G.valid) (j l : ℕ) : G.M (j+l) ≤ G.M l * G.top^j := by
  rw [← G.moments_eq hv, Trial.moment, Trial.moment,
    ← OAI.DilutedSpinGlass.FiniteLaw.expect_mul_right]
  apply OAI.DilutedSpinGlass.FiniteLaw.expect_mono
  intro i
  rw [add_comm j l, pow_add]
  have h := ((G.data hv).unit i).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (G.x_le hv i) j) (pow_nonneg h _)

theorem M_le (hv : G.valid) (j : ℕ) : G.M j ≤ 1 := by
  rw [← G.moments_eq hv, Trial.moment]
  refine le_trans ?_ (le_of_eq ((G.data hv).law.expect_const _))
  apply OAI.DilutedSpinGlass.FiniteLaw.expect_mono
  intro i
  exact pow_le_one₀ ((G.data hv).unit i).1 ((G.data hv).unit i).2

def entry (j : ℕ) : ℝ := G.M (j+1)^3 / (j+1)

theorem bound_entry (hv : G.valid) (j J : ℕ) :
    G.entry (j+J) ≤ G.M (J+1)^3 * (G.top^j / (J+1)) := by
  rw [← mul_div_assoc,entry, Nat.add_assoc]
  have hm := G.M_nn hv (J+1)
  have ht := pow_nonneg G.top_nn j
  refine div_le_div₀ (mul_nonneg (pow_nonneg hm _) ht) ?_ (by positivity) (by simp)
  apply (pow_le_pow_left₀ (G.M_nn hv _) (G.M_shift hv j (J+1)) 3).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one ht (pow_le_one₀ G.top_nn G.top_lt.le) (by decide)) (pow_nonneg hm _)

theorem entry_nonneg (hv : G.valid) (j : ℕ) : 0 ≤ G.entry j :=
  div_nonneg (pow_nonneg (G.M_nn hv _) _) (by positivity)

theorem majorant (J : ℕ) :
    HasSum (fun j => G.top^j / (J+1)) ((G.k+1 : ℝ)/(J+1)) := by
  have ht := (hasSum_geometric_of_lt_one G.top_nn G.top_lt).div_const (J+1:ℝ)
  have h : (1-G.top)⁻¹ = (G.k+1:ℝ) := by
    unfold top
    rw [inv_eq_iff_eq_inv]
    field_simp
    ring
  rwa [h] at ht

theorem entry_sum (hv : G.valid) : Summable G.entry :=
  Summable.of_nonneg_of_le (G.entry_nonneg hv) (fun j => G.bound_entry hv j 0)
    ((G.majorant 0).mul_left (G.M 1^3)).summable

theorem clause_cast (J : ℕ) :
    (G.clause J:ℝ) = (∑ j ∈ range J, G.entry j) + G.M (J+1)^3*((G.k+1 : ℝ)/(J+1)) := by
  simp [clause,entry,M,Rat.cast_sum]

theorem clause_bound (hv : G.valid) (J : ℕ) : ∑' j, G.entry j ≤ (G.clause J:ℝ) := by
  rw [clause_cast,← (G.entry_sum hv).sum_add_tsum_nat_add J]
  exact add_le_add le_rfl (hasSum_le (fun j => G.bound_entry hv j J)
    ((summable_nat_add_iff J).mpr (G.entry_sum hv)).hasSum ((G.majorant J).mul_left _))

theorem clause_limit (hv : G.valid) :
    Tendsto (fun J => (G.clause J:ℝ)) atTop (𝓝 (∑' j, G.entry j)) := by
  simp only [clause_cast]
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun J : ℕ => (G.k+1 : ℝ)/(J+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h.const_div_atTop (G.k+1:ℝ)
  have hs : Tendsto (fun J : ℕ => G.M (J+1)^3 * ((G.k+1 : ℝ)/(J+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hu
      (fun J => mul_nonneg (pow_nonneg (G.M_nn hv _) _) (by positivity))
      (fun J => mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (G.M_nn hv _) (G.M_le hv _)))
  simpa only [add_zero] using (G.entry_sum hv).hasSum.tendsto_sum_nat.add hs

end Grid

end Random3SAT.RationalTest
