module
public import SPAnalysis.FrequencyGrowth
import all SPAnalysis.FrequencyGrowth
public import SPAnalysis.KernelIntegrals
import all SPAnalysis.KernelIntegrals
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

private theorem exp_halves {x : ℝ} (hx : 1≤x) :
    Real.exp x/4 ≤ Real.sinh x ∧ Real.exp x/2 ≤ Real.cosh x := by
  have hi := Real.add_one_le_exp (2*x)
  have e : Real.exp (-x) ≤ Real.exp x/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [mul_comm]
    apply (le_div_iff₀ (Real.exp_pos (-x))).mp
    rw [←Real.exp_sub,sub_neg_eq_add,←two_mul]
    linarith only [hi,hx]
  rw [Real.sinh_eq,Real.cosh_eq]
  constructor <;> linarith only [e,Real.exp_nonneg (-x)]

theorem normalized_density {t : ℝ} (ht : 1≤t) (n : ℕ) (hn : 2*(n:ℝ)^2≤t^2) :
    density n t*(n.factorial:ℝ)*t*(2:ℝ)^((n:ℝ)/2) ≤ 9*(3*t/2)^n*Real.exp (-(Real.pi*t)) := by
  have tp := lt_of_lt_of_le zero_lt_one ht
  have xp : 1≤Real.pi*t := one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three]) ht
  have halves := exp_halves xp
  have halves' := halves
  rw [mul_comm Real.pi t] at halves'
  have ex := Real.exp_pos (Real.pi*t)
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [density_zero tp]
    norm_num
    rw [Real.exp_neg]
    field_simp [tp.ne',(Real.sinh_pos_iff.mpr (lt_of_lt_of_le zero_lt_one xp)).ne',ex.ne']
    nlinarith only [halves.1,halves'.1,Real.exp_pos (t*Real.pi),ex]
  | one =>
    rw [density_one,Real.exp_neg]
    have pw : (2:ℝ)^((1:ℝ)/2) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1:ℝ)/2 ≤ 1)
    norm_num
    apply (mul_le_mul_of_nonneg_left pw (mul_nonneg (div_nonneg (by norm_num) (Real.cosh_pos _).le) tp.le)).trans
    field_simp [ex.ne',(Real.cosh_pos _).ne']
    nlinarith only [halves.2,ex]
  | more j h _ =>
    have j0 : 0≤(j:ℝ) := Nat.cast_nonneg _
    push_cast at hn
    have base := h (by nlinarith only [hn,j0])
    have step : 2*(((j:ℝ)/2)^2+t^2)≤(3*t/2)^2 := by nlinarith only [hn,j0]
    have ne : node j t≠0 := by intro e; exact tp.ne' (by simpa [node] using congrArg Complex.im e)
    have pw : (2:ℝ)^(((j:ℝ)+2)/2)=(2:ℝ)^((j:ℝ)/2)*2 := by
      rw [show ((j:ℝ)+2)/2=(j:ℝ)/2+1 by ring,Real.rpow_add (by norm_num),Real.rpow_one]
    rw [density_step j t ne,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    rw [pw,pow_add (3*t/2) j 2]
    have ineq := mul_le_mul base step (by positivity) (by positivity)
    convert ineq using 1 <;> field_simp <;> ring

/-- Bounds both the gamma tail and its product with any binomial coefficient;
the mode condition is the one checked at the frequency cutoff. -/
theorem integrand_high_frequency {t : ℝ} (ht : 1≤t) (n h : ℕ) (hn : 2*(n:ℝ)^2≤t^2) :
    density n t*‖coefficient (node n t) h‖ ≤ 9*(3*t/2)^n*Real.exp (-Real.pi*t/2)/(t*(n.factorial:ℝ)) := by
  have hd := normalized_density ht n hn
  have hc := coefficient_frequency_bound n h (zero_le_one.trans ht)
  have d0 := density_nonneg n t
  have H := mul_le_mul_of_nonneg_left hc d0
  have e : Real.exp (-(Real.pi*t))*Real.exp (Real.pi*t/2)=Real.exp (-Real.pi*t/2) := by rw [←Real.exp_add]; congr 1; ring
  apply (le_div_iff₀ (mul_pos (zero_lt_one.trans_le ht) (by positivity))).mpr
  calc
    _ ≤ (density n t*(n.factorial:ℝ)*t*(2:ℝ)^((n:ℝ)/2))*Real.exp (Real.pi*t/2) := by
      convert mul_le_mul_of_nonneg_right H (show 0≤t*(n.factorial:ℝ) by positivity) using 1 <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _)).trans_eq (by rw [mul_assoc,e])

end SurveyPropagation.Fourier
