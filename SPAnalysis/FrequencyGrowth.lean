module
public import SPAnalysis.Binomial
import all SPAnalysis.Binomial
public import Mathlib.Analysis.Analytic.Uniqueness
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped BigOperators Topology Real NNReal

namespace SurveyPropagation.Fourier

/-- Cauchy's estimate for the ordinary Taylor coefficient. -/
theorem cauchy_bound {f : ℂ → ℂ} {R B : ℝ} (hR : 0<R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ p : ℂ, ‖p‖=R → ‖f p‖ ≤ B) (h : ℕ) :
    ‖iteratedDeriv h f 0/(h.factorial:ℂ)‖ ≤ B*R⁻¹^h := by
  let radius : ℝ≥0 := ⟨R,hR.le⟩
  have hp := DifferentiableOn.hasFPowerSeriesOnBall (R := radius) hf (show 0<radius from hR)
  have eqn := hp.hasFPowerSeriesAt.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have H := norm_cauchyPowerSeries_le f 0 R h
  change FormalMultilinearSeries.ofScalars ℂ _=cauchyPowerSeries f 0 R at eqn
  rw [←eqn,FormalMultilinearSeries.ofScalars_norm] at H
  have ci : Continuous (fun θ : ℝ => f (circleMap (0:ℂ) R θ)) := by
    apply hf.continuousOn.comp_continuous (continuous_circleMap _ _)
    intro θ; rw [mem_closedBall_zero_iff,norm_circleMap_zero,abs_of_pos hR]
  have avg := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le (ci.norm.intervalIntegrable _ _) (intervalIntegrable_const) (fun θ _ => hb _ (by rw [norm_circleMap_zero,abs_of_pos hR]))
  have pp : 0 < 2*Real.pi := Real.two_pi_pos
  have bound : (2*Real.pi)⁻¹*(∫ θ : ℝ in 0..2*Real.pi, ‖f (circleMap 0 R θ)‖) ≤ B := by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at avg
    exact (mul_le_mul_of_nonneg_left avg (inv_nonneg.mpr pp.le)).trans_eq (by field_simp)
  rw [abs_of_pos hR] at H
  exact H.trans (mul_le_mul_of_nonneg_right bound (by positivity))

private theorem power_cap (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {p : ℂ} (hp : ‖p‖<1) :
    ‖(1-p)^(node n t)‖ ≤ (2:ℝ)^((n:ℝ)/2)*Real.exp (Real.pi*t/2) := by
  have pos : 0 < (1-p).re := by simp only [Complex.sub_re,Complex.one_re]; linarith only [Complex.re_le_norm p,hp]
  have arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl pos)
  have size : ‖1-p‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hp])
  have h := Complex.norm_cpow_le (1-p) (node n t)
  change _ ≤ ‖1-p‖^((n:ℝ)/2)/Real.exp ((1-p).arg*t) at h
  rw [div_eq_mul_inv,←Real.exp_neg] at h
  exact h.trans (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) size (by positivity))
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right arg.le ht]))
    (Real.exp_nonneg _) (Real.rpow_nonneg (by norm_num) _))

/-- Uniform in the Taylor order, including the 8192 moments used at k=3. -/
theorem coefficient_frequency_bound (n h : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖coefficient (node n t) h‖ ≤ (2:ℝ)^((n:ℝ)/2)*Real.exp (Real.pi*t/2) := by
  let f (z : ℂ) := (1-z)^(node n t)
  let B := (2:ℝ)^((n:ℝ)/2)*Real.exp (Real.pi*t/2)
  have diff : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    exact (((hasDerivAt_id z).const_sub 1).cpow_const (c := node n t) (in_slit hz)).differentiableAt.differentiableWithinAt
  have val : iteratedDeriv h f 0/(h.factorial:ℂ)=coefficient (node n t) h := by
    dsimp only [f]
    rw [taylor_derivative _ _ (Metric.mem_ball_self (by norm_num))]
    simp [Nat.factorial_ne_zero]
  have bound (R : ℝ) (hp : 0<R) (hi : R<1) : ‖coefficient (node n t) h‖ ≤ B*R⁻¹^h := by
    rw [←val]
    exact cauchy_bound hp (diff.mono (closedBall_subset_ball hi)) (fun z hz => power_cap n ht (hz.trans_lt hi)) h
  have lim : Tendsto (fun R : ℝ => B*R⁻¹^h) (𝓝[<] 1) (𝓝 B) := by
    have cont : ContinuousAt (fun R : ℝ => B*R⁻¹^h) 1 := continuousAt_const.mul ((continuousAt_id.inv₀ (by norm_num)).pow _)
    simpa using cont.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with R hi hp
  exact bound R hp hi

end SurveyPropagation.Fourier
