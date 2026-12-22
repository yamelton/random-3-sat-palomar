module
public import ThreeSat.Analytic.Amplitude
import all ThreeSat.Analytic.Amplitude
@[expose] public section


/-! Quadratic gain at zero frequency on the singular line. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

theorem phase (x : ℝ) : ‖Complex.exp (x*I)-1‖ ≤ |x| := by
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (abs_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I,map_one,map_one,mul_one,Complex.exp_ofReal_mul_I_re,one_pow,sq_abs]
  have hw := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x/2)) 2
  rw [sq_abs,sq_abs] at hw
  have he := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [hw,he,Real.sin_sq_add_cos_sq (x/2)]

theorem log_cost {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    v * |log v| ≤ 3/8 := by
  rcases hv.1.eq_or_lt with h|h
  · norm_num [← h]
  rw [abs_of_nonpos (Real.log_nonpos hv.1 hv.2)]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(Real.log v) - 1)) h.le
  rw [exp_sub,exp_neg,exp_log h,← mul_div_assoc,mul_inv_cancel₀ h.ne'] at he
  have hh : 1 / exp 1 ≤ 3/8 := (div_le_iff₀ (exp_pos _)).mpr (by linarith [Real.exp_one_gt_d9])
  linarith only [hh,he]

theorem central_atom {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (x : ℝ) :
    ‖atom (Spectrum.root 1 x) v‖ ≤ 3/8 * |x| := by
  rcases hv.1.eq_or_lt with h|h
  · simp only [← h,atom,wave_zero,Complex.ofReal_zero,sub_zero,norm_zero]; positivity
  have he : (Spectrum.root 1 x).val = (1:ℂ)+x*I := by
    apply Complex.ext <;> norm_num [Spectrum.root,Spectrum.node]
  rw [atom,wave_exp h,he,mul_add,mul_one,Complex.exp_add,← Complex.ofReal_exp,exp_log h,
    ← mul_assoc,← Complex.ofReal_mul,← mul_sub_one, norm_mul,Complex.norm_of_nonneg h.le]
  apply (mul_le_mul_of_nonneg_left (phase _) h.le).trans
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_cost hv) (abs_nonneg _)

variable {E D : Experiment} {r : ℝ≥0}

theorem osc_low (h : Safe E r) (s : ℝ) (t : Rear) :
    ‖osc E (Spectrum.root 1 s) t‖ ≤ (1/2)* |s| := by
  rw [osc_eq]
  have hh := ((root_int E).const_mul ((3:ℝ)/8* |s|))
  have he : (∫ p, rootWeight p ∂E.law) ≤ 121/100 := by
    have hu := (Mean.of_int (root_int E)).mono
      (((Mean.of_int E.finite).add (Mean.const E.law 1)).div 2)
      (fun p => by
        have hx := Real.sq_sqrt (xg p).le
        unfold rootWeight; linarith only [hx,sq_nonneg (√(xGap p)-1)])
    exact hu.trans (by have ht := h.inv; unfold Coordinate.inv at ht; linarith)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (signal_int E (Spectrum.root 1 s) t).norm hh ?_).trans ?_)
  · intro p
    change ‖Mellin.signal (Spectrum.root 1 s) t p‖ ≤ _
    rw [Mellin.signal,norm_mul]
    exact mul_le_mul (central_atom (post_ok p) s) (rear_sqrt p t) (norm_nonneg _) (by positivity)
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg s),abs_nonneg s]

theorem central_diff (h : Match E D r) (s : ℝ) (t : Rear) :
    |level E r (Spectrum.root 1 s) t-level D r (Spectrum.root 1 s) t| ≤ 13* |s| := by
  let k := Spectrum.root 1 s
  have hw : level E r k t-level D r k t = 2*(r:ℝ)*(osc E k t-osc D k t).re := by
    simp [level,osc,h.unit]; ring
  rw [hw,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(r:ℝ))]
  apply mul_le_mul h.left.rate _ (abs_nonneg _) (by norm_num)
  exact (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans
    ((add_le_add (osc_low h.left s t) (osc_low h.right s t)).trans (by linarith)))

end ThreeSat.Analytic
