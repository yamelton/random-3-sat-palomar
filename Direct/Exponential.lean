module
public import Criterion.Finite
import all Criterion.Finite
public import Direct.Variational
import all Direct.Variational
@[expose] public section


/-! Two-sided estimates on the negative half-line from the elementary
limit for the exponential. The rational formulas work even at n = 0. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

theorem low_eval (n : ℕ) (x : ℚ) :
    (low n x : ℝ) = (max 0 (1 + (x:ℝ)/((n+1 : ℕ):ℝ)))^(n+1) := by
  simp [low,Rat.cast_max]

theorem low_le (n : ℕ) (x : ℚ) : (low n x : ℝ) ≤ Real.exp x := by
  rw [low_eval]
  let d : ℝ := ((n+1:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : max 0 (1+(x:ℝ)/d) ≤ Real.exp ((x:ℝ)/d) :=
    max_le (Real.exp_pos _).le (by rw [add_comm]; exact Real.add_one_le_exp _)
  apply (pow_le_pow_left₀ (le_max_left _ _) he (n+1)).trans_eq
  rw [← Real.exp_nat_mul,show ((n+1:ℕ):ℝ) = d from rfl, mul_div_cancel₀ _ hd.ne']

theorem low_limit (x : ℚ) : Tendsto (fun n => (low n x : ℝ)) atTop (𝓝 (Real.exp x)) := by
  have hs := tendsto_add_atTop_nat 1
  apply ((Real.tendsto_one_add_div_pow_exp (x:ℝ)).comp hs).congr'
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hs).const_div_atTop (x:ℝ)
  filter_upwards [ht.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with n hn
  change -1 < (x:ℝ)/((n+1:ℕ):ℝ) at hn
  simp only [low_eval, Function.comp_def, max_eq_right (by linarith : 0 ≤ 1 + (x:ℝ)/((n+1:ℕ):ℝ))]

theorem term_le (a x : ℚ) (hx : (x:ℝ) ≤ 0) (n : ℕ) :
    (term a x n : ℝ) ≤ a * Real.exp x := by
  unfold term
  split_ifs with ha
  · rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left (low_le n x) (by exact_mod_cast ha)
  rw [Rat.cast_div,div_eq_mul_inv]
  have hl : 0 < (low n (-x) : ℝ) := by
    rw [low_eval, Rat.cast_neg]
    apply pow_pos
    exact lt_max_of_lt_right (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (neg_nonneg.mpr hx) (by positivity)))
  have hb := low_le n (-x)
  rw [Rat.cast_neg] at hb
  have h := one_div_le_one_div_of_le hl hb
  rw [one_div, one_div, Real.exp_neg, inv_inv] at h
  exact mul_le_mul_of_nonpos_left h (by exact_mod_cast (not_le.mp ha).le)

theorem term_limit (a x : ℚ) :
    Tendsto (fun n => (term a x n : ℝ)) atTop (𝓝 ((a:ℝ)*Real.exp x)) := by
  by_cases ha : 0 ≤ a
  · simp only [term, if_pos ha, Rat.cast_mul]
    exact (low_limit x).const_mul _
  simp only [term, if_neg ha, Rat.cast_div]
  have he := (tendsto_const_nhds (x:=(a:ℝ))).div (low_limit (-x)) (Real.exp_pos _).ne'
  rwa [Rat.cast_neg,Real.exp_neg,div_inv_eq_mul] at he

end Random3SAT.RationalTest
