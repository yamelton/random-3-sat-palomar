module
public import SPAnalysis.Kernels
import all SPAnalysis.Kernels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Complex
open scoped BigOperators Topology Real

namespace SurveyPropagation.Fourier

private def major (s : ℝ) (j : ℕ) := 1+s^2/((j:ℝ)+1)^2

private theorem euler_major (s : ℝ) (hs : 0<s) :
    Tendsto (fun m : ℕ => (Real.pi*s)*∏ j ∈ Finset.range m, major s j)
      atTop (𝓝 (Real.sinh (Real.pi*s))) := by
  have h := (Complex.continuous_im.tendsto _).comp (Complex.tendsto_euler_sin_prod ((s:ℂ)*Complex.I))
  have eqn (j : ℕ) : (1:ℂ)-((s:ℂ)*Complex.I)^2/((j:ℂ)+1)^2 = (major s j:ℂ) := by
    simp [major,mul_pow,Complex.I_sq]; ring
  have prod (j : ℕ) : (∏ i ∈ Finset.range j, (major s i:ℂ))= ((∏ i ∈ Finset.range j, major s i:ℝ):ℂ) := by push_cast; rfl
  change Tendsto (fun m : ℕ => ((Real.pi:ℂ)*((s:ℂ)*Complex.I)*∏ j ∈ Finset.range m, (1-((s:ℂ)*Complex.I)^2/((j:ℂ)+1)^2)).im) atTop _ at h
  simp only [Function.comp_apply,eqn,prod,←mul_assoc,
    ←Complex.ofReal_mul,Complex.sin_mul_I,Complex.sinh_ofReal_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_add,add_zero] at h
  exact h

theorem recurrence_majorant (s : ℝ) (hs : 1≤s) (a m : ℕ) :
    ∏ j ∈ Finset.range m, Real.sqrt (major s (a+j)) ≤ Real.exp (Real.pi*s/2) := by
  have sp := zero_lt_one.trans_le hs
  have pos (j) : 1 ≤ major s j := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))
  let P (n : ℕ) := ∏ j ∈ Finset.range n, major s j
  have mon : Monotone P := monotone_nat_of_le_succ fun j => by
    dsimp only [P]; rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => zero_le_one.trans (pos i)) (pos j)
  have hπ := mul_pos Real.pi_pos sp
  have b : (Real.pi*s)*P (a+m) ≤ Real.sinh (Real.pi*s) :=
    ge_of_tendsto (euler_major s sp) ((eventually_ge_atTop (a+m)).mono fun n hn => mul_le_mul_of_nonneg_left (mon hn) hπ.le)
  have pref : 1≤P a := by simpa [P] using mon (Nat.zero_le a)
  have subprod : (∏ j ∈ Finset.range m, major s (a+j)) ≤ P (a+m) := by
    rw [show P (a+m)=P a*(∏ j ∈ Finset.range m, major s (a+j)) by exact Finset.prod_range_add ..]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => zero_le_one.trans (pos _)) pref
  have pn : 0≤P (a+m) := Finset.prod_nonneg fun i _ => zero_le_one.trans (pos _)
  have large : 1≤Real.pi*s := one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three]) hs
  have sh : Real.sinh (Real.pi*s) ≤ Real.exp (Real.pi*s) := by
    rw [Real.sinh_eq]; linarith only [Real.exp_nonneg (Real.pi*s),Real.exp_nonneg (-(Real.pi*s))]
  have h := subprod.trans ((le_mul_of_one_le_left pn large).trans (b.trans sh))
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  rw [←Finset.prod_pow,←Real.exp_nat_mul]
  simpa only [Real.sq_sqrt (zero_le_one.trans (pos _)),Nat.cast_ofNat,show 2*(Real.pi*s/2)=Real.pi*s by ring] using h

theorem checked_rounding_growth (a m : ℕ) :
    ∏ j ∈ Finset.range m, Real.sqrt (1+(66:ℝ)^2/((a+j:ℕ)+1:ℝ)^2) < 2^160 := by
  have h := recurrence_majorant 66 (by norm_num) a m
  apply h.trans_lt
  have v : Real.pi*66/2 < (160:ℝ)*Real.log 2 := by linarith only [Real.pi_lt_d6,Real.log_two_gt_d9]
  exact (Real.exp_lt_exp.mpr v).trans_eq (by rw [show (160:ℝ)*Real.log 2 = Real.log ((2:ℝ)^160) by rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)])

end SurveyPropagation.Fourier
