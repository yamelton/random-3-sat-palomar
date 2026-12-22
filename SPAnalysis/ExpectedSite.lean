module
public import SPAnalysis.SignLog
import all SPAnalysis.SignLog
public import SPAnalysis.FeatureSpace
import all SPAnalysis.FeatureSpace
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal BigOperators

namespace SurveyPropagation.Fourier

private theorem mode_joint (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (n : ℕ) :
    Integrable (fun z : Pair × ℝ => modeIntegrand n z.2 z.1) ((Response.pairLaw ρ w : Measure Pair).prod volume) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  have ch : Measurable (fun z : Pair × ℝ => character n z.2 z.1) := by
    simp only [character,pair_mode_real,fieldAmplitude,fieldDifference]; fun_prop
  have m : Measurable (fun z : Pair × ℝ => modeIntegrand n z.2 z.1) :=
    ((density_meas n).comp measurable_snd).mul (ch.sub measurable_const)
  cases n with
  | zero =>
    have di : Integrable (density 2) := by simpa using weighted_density_integrable 2 0 (by decide)
    apply ((field_square_int ρ w hw).mul_prod di).mono' m.aestronglyMeasurable
    exact ae_of_all _ fun v => by
      simpa only [modeIntegrand,character,pair_mode_real,pow_zero,one_mul,if_true,Real.norm_eq_abs,mul_comm] using
        zero_density_majorant (fieldDifference v.1) v.2
  | succ j =>
    have di : Integrable (density (j+1)) := by simpa using weighted_density_integrable (j+1) 0 (by omega)
    apply (di.comp_snd μ).mono' m.aestronglyMeasurable
    apply ae_of_all; intro v
    simp only [modeIntegrand,if_neg (Nat.succ_ne_zero j),sub_zero,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (density_nonneg _ _)]
    exact mul_le_of_le_one_right (density_nonneg _ _) (char_bound _ _ _)

def siteSpectrum (ρ : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) : ℝ :=
  density n t*(damping ρ w n t-if n=0 then 1 else 0)

theorem averaged_integrand (ρ : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) :
    (∫ a, modeIntegrand n t a ∂(Response.pairLaw ρ w : Measure Pair))=siteSpectrum ρ w n t := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  have m : Measurable (character n t) := by change Measurable (fun a : Pair => character n t a); simp only [character,pair_mode_real,fieldDifference,fieldAmplitude]; fun_prop
  have i : Integrable (character n t) μ := (integrable_const (μ := μ) (1:ℝ)).mono' m.aestronglyMeasurable (ae_of_all _ (char_bound n t))
  unfold modeIntegrand siteSpectrum
  rw [integral_const_mul,integral_sub (f := character n t)
    (g := fun _ : Pair => if n=0 then (1:ℝ) else 0) i (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,pair_character]

theorem site_spectrum_integrable (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (n : ℕ) :
    Integrable (siteSpectrum ρ w n) := by
  have h := (mode_joint ρ w hw n).integral_prod_right
  change Integrable (fun t : ℝ => ∫ a, modeIntegrand n t a ∂(Response.pairLaw ρ w : Measure Pair)) at h
  simpa only [averaged_integrand] using h

theorem site_int (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (n : ℕ) :
    Integrable (siteMode n) (Response.pairLaw ρ w : Measure Pair) := by
  have h := ((mode_joint ρ w hw n).integral_prod_left).const_mul (1/4:ℝ)
  apply h.congr
  exact ae_of_all _ fun z => by change (1/4)*(∫ t, modeIntegrand n t z)=siteMode n z; rw [integral_mode]; ring

theorem expected_site_mode (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (n : ℕ) :
    (∫ t, siteSpectrum ρ w n t)=4*(∫ z, siteMode n z ∂(Response.pairLaw ρ w : Measure Pair)) := by
  have h := integral_integral_swap (f := fun (z : Pair) (t : ℝ) => modeIntegrand n t z) (mode_joint ρ w hw n)
  simp only [integral_mode,averaged_integrand,integral_const_mul] at h
  exact h.symm

private theorem mode_small (j : ℕ) (a : Pair) : ‖siteMode (j+1) a‖ ≤ (1/2:ℝ)^(j+1) := by
  have d := add_pos a.1.2.1 a.2.2.1
  have pos : 0 ≤ siteRatio a.1 a.2 := div_nonneg (mul_nonneg a.1.2.1.le a.2.2.1.le) d.le
  have up : siteRatio a.1 a.2 ≤ 1/2 := by
    apply (div_le_iff₀ d).mpr
    linarith only [mul_le_of_le_one_right a.1.2.1.le a.2.2.2,mul_le_of_le_one_left a.2.2.1.le a.1.2.2]
  dsimp only [siteMode]
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg pos _) (by positivity))]
  exact (div_le_self (pow_nonneg pos _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (pow_le_pow_left₀ pos up _)

theorem mean_affine (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    Integrable affineCost (Response.pairLaw ρ w : Measure Pair) ∧
    (∫ z, affineCost z ∂(Response.pairLaw ρ w : Measure Pair))=(ρ:ℝ)*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2 := by
  let ν := (signLaw ρ w : Measure Factor)
  have ia := (log_factor_int ρ w hw).1.comp_fst ν
  have ib := (log_factor_int ρ w hw).1.comp_snd ν
  have sm : Integrable (fun z : Pair => -Real.log (z.1:ℝ)+ -Real.log (z.2:ℝ)) (ν.prod ν) := ia.add ib
  have value : affineCost = fun z : Pair => ((-Real.log (z.1:ℝ)+ -Real.log (z.2:ℝ))/2)-Real.log 2 :=
    funext fun z => by unfold affineCost; ring
  rw [value]
  refine ⟨(sm.div_const 2).sub (integrable_const _),?_⟩
  change (∫ z : Pair, ((-Real.log (z.1:ℝ)+ -Real.log (z.2:ℝ))/2)-Real.log 2 ∂ν.prod ν)=_
  rw [integral_sub (sm.div_const 2) (integrable_const _),integral_div,integral_add ia ib,
    integral_fun_fst (fun z : Factor => -Real.log (z:ℝ)),integral_fun_snd (fun z : Factor => -Real.log (z:ℝ)),
    integral_const,measureReal_univ_eq_one,measureReal_univ_eq_one,one_smul,one_smul]
  simp only [sign_log_mean ρ w hw]
  ring

theorem true_site_integrable (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    Integrable (fun z : Pair => siteCost z.1 z.2) (Response.pairLaw ρ w : Measure Pair) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  have i := (log_factor_int ρ w hw).1.comp_fst (signLaw ρ w : Measure Factor)
  apply i.mono' (show Measurable (fun z : Pair => siteCost z.1 z.2) by unfold siteCost normalizer; fun_prop).aestronglyMeasurable
  apply ae_of_all; intro z
  have lo : (z.1:ℝ) ≤ normalizer z.1 z.2 := by
    unfold normalizer; nlinarith only [mul_nonneg z.2.2.1.le (sub_nonneg.mpr z.1.2.2)]
  have up : normalizer z.1 z.2 ≤ 1 := by
    unfold normalizer; nlinarith only [mul_nonneg (sub_nonneg.mpr z.1.2.2) (sub_nonneg.mpr z.2.2.2)]
  unfold siteCost
  rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (normalizer_pos _ _).le up))]
  exact neg_le_neg (Real.log_le_log z.1.2.1 lo)

/-- The Fourier site cost for the actual Poisson fields, with the singular
zero mode regularized before the expectation is taken. Integrals use the entire real line. -/
theorem expected_site_series (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    HasSum (fun n => (1/4:ℝ)*∫ t, siteSpectrum ρ w n t)
      ((∫ z, siteCost z.1 z.2 ∂(Response.pairLaw ρ w : Measure Pair))-
        ((ρ:ℝ)*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2)) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  have sm : Summable (fun j => ∫ z, ‖siteMode j z‖ ∂μ) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((summable_nat_add_iff 1).mpr (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).summable)
    intro j
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono (site_int ρ w hw (j+1)).norm (integrable_const (μ := μ) _) (mode_small j)
  have sum := hasSum_integral_of_summable_integral_norm (site_int ρ w hw) sm
  have val (z : Pair) : (∑' n, siteMode n z)=siteCost z.1 z.2-affineCost z := (site_modes z).tsum_eq
  have af := mean_affine ρ w hw
  have sitei := true_site_integrable ρ w hw
  simp_rw [val] at sum
  rw [integral_sub (f := fun z : Pair => siteCost z.1 z.2) (g := affineCost) sitei af.1,af.2] at sum
  apply sum.congr_fun
  intro n; rw [expected_site_mode ρ w hw]; ring

end SurveyPropagation.Fourier
