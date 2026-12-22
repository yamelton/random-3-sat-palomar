module
public import SPAnalysis.CoefficientMeasure
import all SPAnalysis.CoefficientMeasure
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology Real NNReal FourierTransform

namespace SurveyPropagation.Fourier

private def nearOne (j : ℕ) : Message := ⟨1-Real.exp (-(2*Real.pi*(j:ℝ))),
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),
  sub_lt_self _ (Real.exp_pos _)⟩

private theorem near_log (j : ℕ) : Real.log (1-(nearOne j:ℝ)) = -(2*Real.pi*(j:ℝ)) := by
  change Real.log (1-(1-Real.exp _))=_
  rw [sub_sub_cancel,Real.log_exp]

private theorem near_one : Tendsto (fun j : ℕ => (nearOne j:ℝ)) atTop (𝓝 1) := by
  have hh : Tendsto (fun j : ℕ => 2*Real.pi*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh))

theorem real_oscillations (f : ℝ → ℝ) (fi : Integrable f) :
    Tendsto (fun j : ℕ => ∫ t : ℝ, f t*Real.cos (2*Real.pi*(t*(j:ℝ)))) atTop (𝓝 0) := by
  let F (t : ℝ) := (f t:ℂ)
  have h := (Real.tendsto_integral_exp_smul_cocompact F).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact)
  have re := (Complex.continuous_re.tendsto (0:ℂ)).comp h
  have fe : Integrable F := fi.ofReal
  have val (j : ℕ) : (∫ t : ℝ, 𝐞 (-(t*(j:ℝ))) • F t).re = ∫ t : ℝ, f t*Real.cos (2*Real.pi*(t*j)) := by
    have ci : Integrable (fun t : ℝ => 𝐞 (-(t*(j:ℝ))) • F t) := by
      apply fe.norm.mono'
      · apply AEStronglyMeasurable.smul _ fe.aestronglyMeasurable
        have h : Continuous (fun t : ℝ => 𝐞 (-(t*(j:ℝ)))) := Real.continuous_fourierChar.comp (by fun_prop : Continuous (fun t : ℝ => -(t*(j:ℝ))))
        exact (continuous_subtype_val.comp h).aestronglyMeasurable
      · exact ae_of_all _ fun t => by simp
    have er : (∫ t : ℝ, (𝐞 (-(t*(j:ℝ))) • F t).re)=(∫ t : ℝ, 𝐞 (-(t*(j:ℝ))) • F t).re := integral_re ci
    rw [←er]
    congr 1; funext t
    simp [Circle.smul_def,Real.fourierChar_apply,F,Complex.mul_re,Complex.mul_im,
      Complex.exp_re,mul_neg,Real.cos_neg,mul_comm]
  change Tendsto (fun j : ℕ => (∫ t : ℝ, 𝐞 (-(t*(j:ℝ))) • F t).re) atTop (𝓝 0) at re
  simpa only [val] using re

private theorem nonzero_vanish (r : ℕ) :
    Tendsto (fun j : ℕ => ∫ ω, nonzeroPart r ω*(mark (node ω.1 ω.2) (nearOne j)).re ∂frequencyMeasure)
      atTop (𝓝 0) := by
  let f := nonzeroPart r
  let F (j : ℕ) (ω : Frequencies) := f ω*(mark (node ω.1 ω.2) (nearOne j)).re
  have fi := nonzero_coeff_int r
  have bound (j : ℕ) (ω : Frequencies) : ‖F j ω‖ ≤ ‖f ω‖ := by
    unfold F; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mark_abs_le ..)
  have vanish (ω : Frequencies) : Tendsto (fun j => F j ω) atTop (𝓝 (0:ℝ)) := by
    by_cases hn : ω.1=0
    · simp [F,f,nonzeroPart,hn]
    have hpos : 0 < ((ω.1:ℝ)/2)*(2*Real.pi) := by
      have h : 0 < (ω.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact mul_pos (div_pos h (by norm_num)) (mul_pos (by norm_num) Real.pi_pos)
    have top : Tendsto (fun j : ℕ => (((ω.1:ℝ)/2)*(2*Real.pi))*(j:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hpos
    have nn (j : ℕ) : ‖mark (node ω.1 ω.2) (nearOne j)‖=Real.exp (-((((ω.1:ℝ)/2)*(2*Real.pi))*(j:ℝ))) := by
      rw [mark,Complex.norm_exp,near_log,Complex.mul_re]
      simp [node]; ring_nf
    have decay : Tendsto (fun j => (mark (node ω.1 ω.2) (nearOne j)).re) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun j => (Complex.abs_re_le_norm _).trans_eq (nn j))
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp top)
    simpa only [F,mul_zero] using decay.const_mul (f ω)
  have h := tendsto_integral_of_dominated_convergence (μ := frequencyMeasure) (fun ω => ‖f ω‖)
    (fun j => fi.aestronglyMeasurable.mul (mark_meas (nearOne j)).aestronglyMeasurable) fi.norm
    (fun j => ae_of_all _ (bound j)) (ae_of_all _ vanish)
  simpa using h

private theorem int_times_mark (r : ℕ) (p : Message) :
    Integrable (fun ω => signedCoefficient r ω*(mark (node ω.1 ω.2) p).re) frequencyMeasure := by
  have fi := signed_coefficient_int r
  apply fi.norm.mono' (fi.aestronglyMeasurable.mul (mark_meas p).aestronglyMeasurable)
  exact ae_of_all _ fun ω => by change ‖signedCoefficient r ω*(mark (node ω.1 ω.2) p).re‖ ≤ _; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mark_abs_le ..)

/-- Undamped Fourier mass for one moment. This determines the additive one-half
in the paper's Fourier formula directly from the actual zero-intensity response. -/
theorem coefficient_mass (r : ℕ) : (∫ ω, signedCoefficient r ω ∂frequencyMeasure) = -2/((r:ℝ)+1) := by
  let v (t : ℝ) := signedCoefficient r (0,t)
  let u (j : ℕ) (t : ℝ) := v t*Real.cos (2*Real.pi*(t*(j:ℝ)))
  have vi : Integrable v := zero_coefficient_integrable r
  have vm : Measurable v := (signed_meas r).comp (measurable_const.prodMk measurable_id)
  have ui (j) : Integrable (u j) := by
    apply vi.norm.mono' (vm.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.mul continuous_const))).measurable).aestronglyMeasurable
    exact ae_of_all _ fun t => by change ‖v t*Real.cos _‖ ≤ _; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have um (j : ℕ) : Measurable (u j) := vm.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.mul continuous_const))).measurable
  have zi (j : ℕ) := lift_zero (um j) (ui j)
  have ni (j : ℕ) : Integrable (fun ω => nonzeroPart r ω*(mark (node ω.1 ω.2) (nearOne j)).re) frequencyMeasure := by
    have i := nonzero_coeff_int r
    apply i.norm.mono' (i.aestronglyMeasurable.mul (mark_meas (nearOne j)).aestronglyMeasurable)
    exact ae_of_all _ fun ω => by change ‖nonzeroPart r ω*(mark (node ω.1 ω.2) (nearOne j)).re‖ ≤ _; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mark_abs_le ..)
  have split (j : ℕ) (ω : Frequencies) : signedCoefficient r ω*(mark (node ω.1 ω.2) (nearOne j)).re =
      zeroLift (u j) ω+nonzeroPart r ω*(mark (node ω.1 ω.2) (nearOne j)).re := by
    rcases ω with ⟨n,t⟩
    cases n with
    | zero =>
      simp only [zeroLift,nonzeroPart,if_true,zero_mul,add_zero,u,v]
      congr 1
      simp [mark,near_log,node,Complex.exp_re,Complex.mul_re,Complex.mul_im]
      congr 1; ring
    | succ n => simp [zeroLift,nonzeroPart]
  have split_int (j : ℕ) : (∫ ω, signedCoefficient r ω*(mark (node ω.1 ω.2) (nearOne j)).re ∂frequencyMeasure) =
      (∫ t, u j t)+(∫ ω, nonzeroPart r ω*(mark (node ω.1 ω.2) (nearOne j)).re ∂frequencyMeasure) := by
    simp_rw [split j]
    rw [integral_add (f := zeroLift (u j)) (g := fun ω => nonzeroPart r ω*(mark (node ω.1 ω.2) (nearOne j)).re) (zi j) (ni j)]
    rw [integral_zeroLift (um j) (ui j)]
  have van : Tendsto (fun j : ℕ => ∫ ω, signedCoefficient r ω*(mark (node ω.1 ω.2) (nearOne j)).re ∂frequencyMeasure) atTop (𝓝 0) := by
    simp_rw [split_int]; simpa only [zero_add] using (real_oscillations v vi).add (nonzero_vanish r)
  have eqn (j : ℕ) : (∫ ω, signedCoefficient r ω*(mark (node ω.1 ω.2) (nearOne j)).re ∂frequencyMeasure)=
      2*(nearOne j:ℝ)^(r+1)/((r:ℝ)+1)+(∫ ω, signedCoefficient r ω ∂frequencyMeasure) := by
    have h := integral_coefficient_feature r (nearOne j)
    simp only [feature,mul_sub,mul_one] at h
    rw [integral_sub (int_times_mark r (nearOne j)) (signed_coefficient_int r)] at h
    linarith only [h]
  have lim := ((((near_one.pow (r+1)).const_mul 2).div_const ((r:ℝ)+1)).add_const (∫ ω, signedCoefficient r ω ∂frequencyMeasure))
  have h := tendsto_nhds_unique van (lim.congr fun j => (eqn j).symm)
  rw [one_pow,mul_one] at h
  rw [neg_div]
  linarith only [h]

end SurveyPropagation.Fourier
