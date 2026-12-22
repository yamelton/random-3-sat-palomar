module
public import SPAnalysis.Common
import all SPAnalysis.Common
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SurveyPropagation

/-- The maximum of rⁿ(1-r), including the normalization by n+1. -/
theorem sharp_inverse_point (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    ((n:ℝ)+1)*r^n*(1-r) ≤ ((n:ℝ)/((n:ℝ)+1))^n := by
  by_cases hz : r=0
  · subst r
    simp only [zero_pow hn.ne',mul_zero,zero_mul]
    positivity
  have rp := lt_of_le_of_ne hr (Ne.symm hz)
  let N : ℝ := n
  have np : 0 < N := by dsimp [N]; exact_mod_cast hn
  let s := N/(N+1)
  have sp : 0 < s := div_pos np (by positivity)
  have bern := one_add_mul_le_pow (show -2 ≤ s/r-1 by linarith [div_pos sp rp]) n
  have arg : 1+(s/r-1)=s/r := by ring
  rw [arg,div_pow] at bern
  have key : (N+1)*(1-r) ≤ 1+N*(s/r-1) := by
    dsimp [s]
    field_simp [rp.ne',(by positivity : N+1 ≠ 0)]
    nlinarith only [sq_nonneg ((N+1)*r-N)]
  have final := (le_div_iff₀ (pow_pos rp n)).mp (key.trans bern)
  dsimp only [s,N] at final
  linarith only [final]

theorem half_sharp_inverse {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)/((n:ℝ)+1))^n ≤ 1/2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := one_add_mul_le_pow (show -2 ≤ 1/(n:ℝ) by linarith [one_div_pos.mpr np]) n
  have hd : (1:ℝ)+1/n = ((n:ℝ)+1)/n := by field_simp
  rw [hd,div_pow] at h
  have two : (1:ℝ)+(n:ℝ)*(1/n)=2 := by field_simp; norm_num
  rw [two,le_div_iff₀ (pow_pos np n)] at h
  rw [div_pow,div_le_div_iff₀ (pow_pos (by positivity) n) (by norm_num)]
  linarith only [h]

/-- Sharp cap used for both the full moment metric and its finite heads. -/
theorem sharp_inverse_moment (x : Law) (fin : finiteInverse x) (n : ℕ) (hn : 0 < n) :
    moment x (n+1) ≤ (inverseMoment x-1)*((n:ℝ)/((n:ℝ)+1))^n/((n:ℝ)+1) := by
  let C := ((n:ℝ)/((n:ℝ)+1))^n/((n:ℝ)+1)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have cn : 0 ≤ C := by dsimp [C]; positivity
  have bound (r : Message) : (r:ℝ)^(n+1) ≤ C*(((1-(r:ℝ))⁻¹)-1) := by
    have h := sharp_inverse_point n hn r.2.1
    have raw := mul_le_mul_of_nonneg_right h r.2.1
    have den := sub_pos.mpr r.2.2
    dsimp only [C]
    rw [pow_succ]
    field_simp [den.ne',(by positivity : (n:ℝ)+1 ≠ 0)]
    nlinarith only [raw]
  let f (r : Message) := (1-(r:ℝ))⁻¹
  have hi : Integrable f (x : Measure Message) := fin
  have diff := hi.sub (integrable_const (1:ℝ))
  have cmp := integral_mono (integrable_monomial x (n+1)) (diff.const_mul C) bound
  change _ ≤ ∫ r, C*(f r-1) ∂(x : Measure Message) at cmp
  rw [integral_const_mul,integral_sub hi (integrable_const 1),integral_const,measureReal_univ_eq_one,one_smul] at cmp
  change moment x (n+1) ≤ C*(inverseMoment x-1) at cmp
  dsimp only [C] at cmp
  exact cmp.trans_eq (by ring)

theorem simple_inverse_moment (x : Law) (fin : finiteInverse x) (n : ℕ) (hn : 0 < n) :
    moment x (n+1) ≤ (inverseMoment x-1)/(2*((n:ℝ)+1)) := by
  have lower : 1 ≤ inverseMoment x := by
    have hh := moment_head_le_inverse x fin 1
    simpa [moment] using hh
  have b := mul_le_mul_of_nonneg_left (half_sharp_inverse hn) (sub_nonneg.mpr lower)
  have hi := div_le_div_of_nonneg_right b (show 0 ≤ (n:ℝ)+1 by positivity)
  exact (sharp_inverse_moment x fin n hn).trans (hi.trans_eq (by rw [div_mul_eq_div_div]; ring))

end SurveyPropagation
