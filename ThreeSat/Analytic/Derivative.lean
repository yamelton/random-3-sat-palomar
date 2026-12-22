module
public import ThreeSat.Analytic.Motion
import all ThreeSat.Analytic.Motion
@[expose] public section


/-! Holomorphy of the Mellin expectations throughout the strip.
A first inverse moment suffices for differentiating under the integral. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

namespace Motion
theorem log_cost {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x ^ ((1:ℝ)/40) * |log x| ≤ 40 := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h]
  rw [Real.rpow_def_of_pos h,abs_of_nonpos (Real.log_nonpos hx.1 hx.2)]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(Real.log x * (1/40))))
    (exp_pos (Real.log x * (1/40))).le
  rw [← Real.exp_add,add_neg_cancel,exp_zero] at he
  linarith only [he,exp_pos (Real.log x * (1/40))]

variable (m : Motion)

theorem g_le {z : ℂ} (hz : z ∈ strip (19/40)) (p : Point) :
    ‖m.g z p‖ ≤ 80 * xGap p := by
  rw [g,norm_mul]
  have hw (x a : ℝ) (ha : |a| ≤ 1) : ‖(log x:ℂ)*a*I‖ ≤ |log x| := by
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ha
  have hh := (norm_add_le _ _).trans (add_le_add (hw (post p) m.c m.hc) (hw (pre p) m.e m.he))
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
  rw [mul_add,f,norm_mul,show (80:ℝ)=40+40 by norm_num,add_mul]
  apply add_le_add
  · rw [mul_right_comm]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right (m.front_est hz p) (abs_nonneg _)).trans
      (log_cost (post_ok _))) (m.rear_le hz p) (norm_nonneg _) (by norm_num)
  · apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (m.front_le hz p)) (abs_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_right (m.rear_est hz p) (abs_nonneg _)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (log_cost (Ioc_subset_Icc_self (pre_ok _))) (xg p).le

theorem f_deriv {z : ℂ} (hz : z ∈ strip (19/40)) (p : Point) :
    HasDerivAt (fun w => m.f w p) (m.g z p) z := by
  rcases (post_ok p).1.eq_or_lt with h|h
  · have he : ∀ᶠ w in 𝓝 z, (0:ℂ) = m.f w p := by
      have hh : Continuous (fun w => (m.A w).re) := by unfold A; fun_prop
      filter_upwards [hh.continuousAt.eventually (lt_mem_nhds (m.A_pos hz))] with w hw
      have hn : m.A w ≠ 0 := by
        intro h'; change 0 < (m.A w).re at hw; simp [h'] at hw
      simp [f,← h,wave,hn]
    rw [g,m.f_zero hz h.symm,zero_mul]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq (he.mono fun _ h => h.symm)
  have h₁ : HasDerivAt m.A ((m.c:ℂ)*I) z := by
    simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul (m.c:ℂ)).mul_const I).const_add m.a)
  have h₂ : HasDerivAt m.B ((m.e:ℂ)*I) z := by
    simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul (m.e:ℂ)).mul_const I).const_add m.b)
  unfold g f
  simp_rw [wave_exp h,wave_exp (pre_ok p).1]
  convert! (h₁.const_mul (log (post p):ℂ)).cexp.mul
    (h₂.const_mul (log (pre p):ℂ)).cexp using 1
  ring

theorem inner {z w : ℂ} (hz : z ∈ strip (9/20)) (hw : w ∈ Metric.ball z (1/40)) :
    w ∈ strip (19/40) := by
  have he := (Complex.abs_im_le_norm (w-z)).trans_lt (by
    simpa only [Metric.mem_ball,dist_eq_norm] using hw)
  rw [Complex.sub_im] at he
  change |z.im| ≤ 9/20 at hz
  change |w.im| ≤ 19/40
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp he).1,(abs_le.mp hz).1],
    by linarith [(abs_lt.mp he).2,(abs_le.mp hz).2]⟩

theorem M_diff (E : Experiment) : DifferentiableOn ℂ (m.M E) (strip (9/20)) := by
  intro z hz
  have hz' := inner hz (Metric.mem_ball_self (by norm_num))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=m.f) (F':=m.g) (μ:=E.law) (x₀:=z) (Metric.ball_mem_nhds z (show (0:ℝ)<1/40 by norm_num))
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by unfold f wave; fun_prop))
    (m.f_int hz' E) (Measurable.aestronglyMeasurable (by unfold g f wave; fun_prop))
    (ae_of_all _ fun p w hw => m.g_le (inner hz hw) p) (E.finite.const_mul 80)
    (ae_of_all _ fun p w hw => m.f_deriv (inner hz hw) p)
  exact he.2.differentiableAt.differentiableWithinAt

end Motion
end ThreeSat.Analytic
