module
public import SPAnalysis.FieldModes
import all SPAnalysis.FieldModes
public import SPAnalysis.ZeroKernel
import all SPAnalysis.ZeroKernel
public import SPAnalysis.ResponseTests
import all SPAnalysis.ResponseTests
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate NNReal

namespace SurveyPropagation.Fourier

abbrev Pair := Factor × Factor

def affineCost (ab : Pair) : ℝ := -(Real.log (ab.1:ℝ)+Real.log (ab.2:ℝ))/2-Real.log 2

def siteMode : ℕ → Pair → ℝ
  | 0,ab => -Real.log (Real.cosh (fieldDifference ab/2))
  | j+1,ab => (siteRatio ab.1 ab.2)^(j+1)/((j:ℝ)+1)

def character (n : ℕ) (t : ℝ) (ab : Pair) : ℝ :=
  (mode (node n t) ab.1*conj (mode (node n t) ab.2)).re

def modeIntegrand (n : ℕ) (t : ℝ) (ab : Pair) : ℝ :=
  density n t*(character n t ab-(if n=0 then 1 else 0))

theorem char_bound (n : ℕ) (t : ℝ) (ab : Pair) : |character n t ab| ≤ 1 := by
  have nn : 0 ≤ (node n t).re := by dsimp [node]; positivity
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_conj]
  exact mul_le_one₀ (norm_mode_le_one nn ab.1) (norm_nonneg _) (norm_mode_le_one nn ab.2)

private theorem amp_cosh (ab : Pair) :
    fieldAmplitude ab.1 ab.2*(2*Real.cosh (fieldDifference ab/2)) = (ab.1:ℝ)+(ab.2:ℝ) := by
  let V := fieldAmplitude ab.1 ab.2
  let y := fieldDifference ab
  have vp : 0 < V := Real.sqrt_pos.mpr (mul_pos ab.1.2.1 ab.2.2.1)
  have lv : Real.log V = (Real.log (ab.1:ℝ)+Real.log (ab.2:ℝ))/2 := by
    rw [show V=Real.sqrt ((ab.1:ℝ)*(ab.2:ℝ)) from rfl,Real.log_sqrt (mul_nonneg ab.1.2.1.le ab.2.2.1.le),
      Real.log_mul ab.1.2.1.ne' ab.2.2.1.ne']
  have ea : V*Real.exp (y/2)=(ab.1:ℝ) := by
    rw [←Real.exp_log vp,←Real.exp_add,lv,show (Real.log (ab.1:ℝ)+Real.log (ab.2:ℝ))/2+y/2=Real.log (ab.1:ℝ) by unfold y fieldDifference; ring,Real.exp_log ab.1.2.1]
  have eb : V*Real.exp (-(y/2))=(ab.2:ℝ) := by
    rw [←Real.exp_log vp,←Real.exp_add,lv,show (Real.log (ab.1:ℝ)+Real.log (ab.2:ℝ))/2+ -(y/2)=Real.log (ab.2:ℝ) by unfold y fieldDifference; ring,Real.exp_log ab.2.2.1]
  change V*(2*Real.cosh (y/2))=_
  rw [Real.cosh_eq]; linarith only [ea,eb]

theorem ratio_eq (ab : Pair) :
    siteRatio ab.1 ab.2=fieldAmplitude ab.1 ab.2*(2*Real.cosh (fieldDifference ab/2))⁻¹ := by
  have vp : 0 ≤ (ab.1:ℝ)*(ab.2:ℝ) := mul_nonneg ab.1.2.1.le ab.2.2.1.le
  have v2 : (fieldAmplitude ab.1 ab.2)^2=(ab.1:ℝ)*(ab.2:ℝ) := Real.sq_sqrt vp
  unfold siteRatio
  apply (div_eq_iff (add_pos ab.1.2.1 ab.2.2.1).ne').2
  rw [←amp_cosh ab]
  field_simp [(Real.cosh_pos (fieldDifference ab/2)).ne']
  linarith only [v2]

theorem zero_site_log_fields (a b : Factor) : siteMode 0 (a,b)=
    (Real.log (a:ℝ)+Real.log (b:ℝ))/2+Real.log 2-Real.log ((a:ℝ)+(b:ℝ)) := by
  have h := congrArg Real.log (amp_cosh (a,b))
  have v0 : 0 < fieldAmplitude a b := Real.sqrt_pos.mpr (mul_pos a.2.1 b.2.1)
  rw [Real.log_mul v0.ne' (mul_pos (by norm_num) (Real.cosh_pos _)).ne',
    Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.cosh_pos _).ne',
    fieldAmplitude,Real.log_sqrt (mul_nonneg a.2.1.le b.2.1.le),
    Real.log_mul a.2.1.ne' b.2.1.ne'] at h
  change -Real.log (Real.cosh (fieldDifference (a,b)/2))=_
  linarith only [h]

theorem site_decomposition (ab : Pair) :
    siteCost ab.1 ab.2-affineCost ab = -Real.log (1-siteRatio ab.1 ab.2)+siteMode 0 ab := by
  let R := siteRatio ab.1 ab.2
  let V := fieldAmplitude ab.1 ab.2
  let y := fieldDifference ab
  have R1 : R < 1 := by
    apply (div_lt_one (add_pos ab.1.2.1 ab.2.2.1)).2
    linarith only [mul_le_of_le_one_right ab.1.2.1.le ab.2.2.2,ab.2.2.1]
  have v0 : 0 < V := Real.sqrt_pos.mpr (mul_pos ab.1.2.1 ab.2.2.1)
  have den : normalizer ab.1 ab.2 = ((ab.1:ℝ)+(ab.2:ℝ))*(1-R) := by
    unfold R siteRatio normalizer
    field_simp [(add_pos ab.1.2.1 ab.2.2.1).ne']
  have logA : Real.log V = (Real.log (ab.1:ℝ)+Real.log (ab.2:ℝ))/2 := by
    rw [show V=Real.sqrt ((ab.1:ℝ)*(ab.2:ℝ)) from rfl,Real.log_sqrt (mul_nonneg ab.1.2.1.le ab.2.2.1.le),Real.log_mul ab.1.2.1.ne' ab.2.2.1.ne']
  have logS : Real.log ((ab.1:ℝ)+(ab.2:ℝ)) = Real.log V+Real.log 2+Real.log (Real.cosh (y/2)) := by
    rw [←amp_cosh ab,Real.log_mul v0.ne' (mul_pos (by norm_num) (Real.cosh_pos _)).ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.cosh_pos _).ne']; ring
  rw [siteCost,den,Real.log_mul (add_pos ab.1.2.1 ab.2.2.1).ne' (sub_pos.mpr R1).ne',logS,logA]
  unfold affineCost siteMode y R; ring

theorem site_modes (ab : Pair) :
    HasSum (fun n => siteMode n ab) (siteCost ab.1 ab.2-affineCost ab) := by
  let R := siteRatio ab.1 ab.2
  have R0 : 0 ≤ R := div_nonneg (mul_nonneg ab.1.2.1.le ab.2.2.1.le) (add_pos ab.1.2.1 ab.2.2.1).le
  have R1 : R < 1 := by
    apply (div_lt_one (add_pos ab.1.2.1 ab.2.2.1)).2
    linarith only [mul_le_of_le_one_right ab.1.2.1.le ab.2.2.2,ab.2.2.1]
  have h := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg R0).trans_lt R1)
  have h' : HasSum (fun j => siteMode (j+1) ab) (-Real.log (1-R)) := by
    simpa only [siteMode,Nat.cast_succ] using h
  rw [site_decomposition]
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one,add_sub_cancel_right] using h'

theorem mode_integrable (n : ℕ) (ab : Pair) : Integrable (fun t : ℝ => modeIntegrand n t ab) := by
  cases n with
  | zero => simpa only [modeIntegrand,character,pair_mode_real,pow_zero,one_mul,if_true] using zero_density_integrable (fieldDifference ab)
  | succ j =>
    have di : Integrable (density (j+1)) := by simpa using weighted_density_integrable (j+1) 0 (by omega)
    have me : Measurable (fun t : ℝ => modeIntegrand (j+1) t ab) := by
      simp only [modeIntegrand,character,pair_mode_real,if_neg (Nat.succ_ne_zero _),sub_zero]
      exact (density_continuous _ (by omega)).measurable.mul (by fun_prop)
    apply di.mono' me.aestronglyMeasurable
    exact ae_of_all _ fun t => by
      simp only [modeIntegrand,if_neg (Nat.succ_ne_zero _),sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nonneg _ _)]
      exact mul_le_of_le_one_right (density_nonneg _ _) (char_bound _ _ _)

/-- Whole-line normalization of each Fourier term before averaging fields. -/
theorem integral_mode (n : ℕ) (ab : Pair) : (∫ t : ℝ, modeIntegrand n t ab)=4*siteMode n ab := by
  cases n with
  | zero =>
    simpa only [modeIntegrand,siteMode,character,pair_mode_real,pow_zero,one_mul,if_true,neg_mul,mul_neg] using zero_density_reconstruction (fieldDifference ab)
  | succ j =>
    simp only [modeIntegrand,character,pair_mode_real,if_neg (Nat.succ_ne_zero _),sub_zero]
    have f (t : ℝ) : density (j+1) t*((fieldAmplitude ab.1 ab.2)^(j+1)*Real.cos (t*fieldDifference ab)) =
        (fieldAmplitude ab.1 ab.2)^(j+1)*(density (j+1) t*Real.cos (t*fieldDifference ab)) := by ring
    simp_rw [f]
    rw [integral_const_mul,positive_density_reconstruction]
    simp only [siteMode,ratio_eq,mul_pow]; ring

end SurveyPropagation.Fourier
