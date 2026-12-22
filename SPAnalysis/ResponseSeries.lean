module
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section


noncomputable section
open MeasureTheory Set Complex Metric
open scoped BigOperators NNReal ENNReal

namespace SurveyPropagation.Response

private def posMap (q s w : ℝ) (z : ℂ) : ℂ := (q+w*z)/(1-s*z)
private def negMap (q : ℝ) (z : ℂ) : ℂ := q*(1-z)/(1-q*z)
private def maps (r : ℕ) (q s w : ℝ) (z : ℂ) : ℂ := posMap q s w z^r+negMap q z^r

private theorem denom {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < ‖1-(s:ℂ)*z‖ ∧ 1-s ≤ ‖1-(s:ℂ)*z‖ := by
  have tr := norm_sub_norm_le (1:ℂ) ((s:ℂ)*z)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s0] at tr
  have cmp := mul_le_of_le_one_right s0 hz
  constructor <;> linarith only [tr,cmp,s1]

private theorem disk {q s w : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (s0 : 0 ≤ s) (s1 : s < 1)
    (w0 : 0 ≤ w) (sum : q+s+w=1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖posMap q s w z‖ ≤ 1 ∧ ‖negMap q z‖ ≤ 1 := by
  constructor
  · rw [posMap,norm_div,div_le_one (denom s0 s1 hz).1]
    have up := norm_add_le (q:ℂ) ((w:ℂ)*z)
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg q0,abs_of_nonneg w0] at up
    linarith only [up,mul_le_of_le_one_right w0 hz,sum,(denom s0 s1 hz).2]
  · rw [negMap,norm_div,div_le_one (denom q0 q1 hz).1]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm]
    have re := (Complex.re_le_norm z).trans hz
    have nn := mul_nonneg (sub_nonneg.mpr q1.le)
      (show 0 ≤ 1+q-2*q*z.re by nlinarith only [q1.le,mul_le_of_le_one_right q0 re])
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith only [nn]

private theorem derivative (r : ℕ) {q s w : ℝ} (sum : q+s+w=1) :
    HasDerivAt (maps r q s w) ((r:ℂ)*(q:ℂ)^(r-1)*(w:ℂ)*(1-q)) 0 := by
  have za := hasDerivAt_id (0:ℂ)
  have po := ((za.const_mul (w:ℂ)).const_add (q:ℂ)).div ((za.const_mul (s:ℂ)).const_sub (1:ℂ)) (by simp)
  have ne := ((za.const_sub 1).const_mul (q:ℂ)).div ((za.const_mul (q:ℂ)).const_sub 1) (by simp)
  have h := (po.pow r).add (ne.pow r)
  have eqn : (q:ℂ)+(s:ℂ)+(w:ℂ)=1 := by exact_mod_cast sum
  convert! h using 1
  simp
  linear_combination -(r:ℂ)*(q:ℂ)^(r-1)*(q:ℂ)*eqn

/-- A bounded Taylor series for the two oriented insertions. Its first
coefficient contains the unforced mass w, which is small at large k. -/
theorem insertion_series (r : ℕ) {q s w : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (s0 : 0 ≤ s) (s1 : s < 1) (w0 : 0 ≤ w) (sum : q+s+w=1) :
    ∃ B : ℕ → ℝ, (∀ h, |B h| ≤ 2) ∧ B 1=(r:ℝ)*q^(r-1)*w*(1-q) ∧
      ∀ p : Message, HasSum (fun h => B h*(p:ℝ)^h)
        (((q+w*(p:ℝ))/(1-s*(p:ℝ)))^r+(q*(1-(p:ℝ))/(1-q*(p:ℝ)))^r) := by
  let F := maps r q s w
  let P := cauchyPowerSeries F 0 1
  have dom (z : ℂ) (hz : z ∈ closedBall 0 (1:ℝ)) : ‖z‖ ≤ 1 := by simpa using hz
  have diff : DifferentiableOn ℂ F (closedBall 0 1) := by
    intro z hz
    have d₁ : 1-(s:ℂ)*z ≠ 0 := norm_pos_iff.mp (denom s0 s1 (dom z hz)).1
    have d₂ : 1-(q:ℂ)*z ≠ 0 := norm_pos_iff.mp (denom q0 q1 (dom z hz)).1
    change DifferentiableWithinAt ℂ (fun v : ℂ =>
      (((q:ℂ)+w*v)/(1-s*v))^r+((q:ℂ)*(1-v)/(1-q*v))^r) _ z
    fun_prop (disch := assumption)
  have series : HasFPowerSeriesOnBall F P 0 1 := diff.hasFPowerSeriesOnBall (R := 1) (by norm_num)
  have bound (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖F z‖ ≤ 2 := by
    have ds := disk q0 q1 s0 s1 w0 sum hz
    exact (norm_add_le _ _).trans (by
      rw [norm_pow,norm_pow]; linarith only [pow_le_one₀ (n := r) (norm_nonneg _) ds.1,pow_le_one₀ (n := r) (norm_nonneg _) ds.2])
  have cir (θ : ℝ) : ‖F (circleMap 0 1 θ)‖ ≤ 2 := bound _ (by simp)
  have continuous : Continuous (fun θ : ℝ => ‖F (circleMap 0 1 θ)‖) :=
    (diff.continuousOn.comp_continuous (continuous_circleMap _ _) (fun θ => by simp [Metric.mem_closedBall])).norm
  have int : (∫ θ : ℝ in 0..2*Real.pi, ‖F (circleMap 0 1 θ)‖) ≤ ∫ _ : ℝ in 0..2*Real.pi, (2:ℝ) :=
    intervalIntegral.integral_mono (f := fun θ : ℝ => ‖F (circleMap 0 1 θ)‖) (g := fun _ => (2:ℝ)) Real.two_pi_pos.le (continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) cir
  have ub : (∫ θ : ℝ in 0..2*Real.pi, ‖F (circleMap 0 1 θ)‖) ≤ (2*Real.pi)*2 := by
    simpa using int
  have pc (n : ℕ) : ‖P.coeff n‖ ≤ 2 := by
    have est := norm_cauchyPowerSeries_le F 0 1 n
    change ‖P n‖ ≤ _ at est
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef] at est
    norm_num only [abs_one,inv_one,one_pow,mul_one] at est
    have h := mul_le_mul_of_nonneg_left ub (inv_nonneg.mpr Real.two_pi_pos.le)
    rw [←mul_assoc,inv_mul_cancel₀ Real.two_pi_pos.ne',one_mul] at h
    exact est.trans h
  have deriv1 := (series.hasFPowerSeriesAt.hasDerivAt).unique (derivative r sum)
  change P.coeff 1 = _ at deriv1
  refine ⟨fun h => (P.coeff h).re,fun h => (Complex.abs_re_le_norm _).trans (pc h),?_,?_⟩
  · change (P.coeff 1).re = _
    rw [deriv1]
    norm_cast
  · intro p
    have hp : (p:ℂ) ∈ Metric.eball (0:ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right]
      change ‖(p:ℂ)‖ₑ < ((1 : ℝ≥0) : ℝ≥0∞)
      rw [enorm_lt_coe]
      change ‖(p:ℂ)‖ < 1
      exact (show ‖(p:ℂ)‖ < 1 by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.2.1] using p.2.2)
    have hs := series.hasSum hp
    simp only [zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at hs
    have eqn : F (p:ℂ) = (((q+w*(p:ℝ))/(1-s*(p:ℝ)))^r+(q*(1-(p:ℝ))/(1-q*(p:ℝ)))^r : ℝ) := by
      dsimp [F,maps,posMap,negMap]; push_cast; rfl
    rw [eqn] at hs
    have hh := Complex.reCLM.hasSum hs
    convert! hh using 1
    · funext h
      simp only [Complex.reCLM_apply,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero]; ring

end SurveyPropagation.Response

