module
public import SPAnalysis.KernelIntegrals
import all SPAnalysis.KernelIntegrals
public import SPAnalysis.SiteTail
import all SPAnalysis.SiteTail
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section


noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators ComplexConjugate NNReal

namespace SurveyPropagation.Fourier

def fieldDifference (ab : Factor × Factor) : ℝ := Real.log (ab.1:ℝ)-Real.log (ab.2:ℝ)

private theorem amp_pos (a b : Factor) : 0 < fieldAmplitude a b :=
  Real.sqrt_pos.mpr (mul_pos a.2.1 b.2.1)

private theorem amp_le (a b : Factor) : fieldAmplitude a b ≤ 1 := by
  simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ a.2.2 b.2.1.le b.2.2)

theorem pair_mode_real (n : ℕ) (t : ℝ) (ab : Factor × Factor) :
    (mode (node n t) ab.1 * conj (mode (node n t) ab.2)).re =
    (fieldAmplitude ab.1 ab.2)^n * Real.cos (t*fieldDifference ab) := by
  unfold mode
  rw [←Complex.exp_conj,←Complex.exp_add,Complex.exp_re]
  have amp := Real.log_sqrt (mul_nonneg ab.1.2.1.le ab.2.2.1.le)
  change Real.log (fieldAmplitude ab.1 ab.2) = _ at amp
  rw [Real.log_mul ab.1.2.1.ne' ab.2.2.1.ne'] at amp
  have v : Real.exp ((n:ℝ)/2*Real.log (ab.1:ℝ)+(n:ℝ)/2*Real.log (ab.2:ℝ)) =
      (fieldAmplitude ab.1 ab.2)^n := by
    rw [←Real.exp_log (amp_pos ab.1 ab.2),←Real.exp_nat_mul,amp]; congr 1; ring
  simp only [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,node,mul_zero,zero_add,sub_zero]
  rw [v]
  congr 2
  dsimp only [fieldDifference]
  ring

/-- The expected cosine at every mode, with its attenuation by the two actual
sign fields. The case n = 0 is the characteristic function of their difference. -/
theorem fields_cos (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (n : ℕ) (t : ℝ) :
    (∫ ab, (fieldAmplitude ab.1 ab.2)^n * Real.cos (t*fieldDifference ab)
      ∂(fields k hk α x : Measure (Factor × Factor))) =
    damping (countRate k α) (productLaw (k-1) (by omega) x) n t := by
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let F (ab : Factor × Factor) := mode (node n t) ab.1 * conj (mode (node n t) ab.2)
  have pos : 0 ≤ (node n t).re := by dsimp [node]; positivity
  have ii : Integrable F μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (show Measurable F by unfold F mode; fun_prop).aestronglyMeasurable
    apply ae_of_all
    intro ab
    dsimp [F]; rw [norm_mul,norm_conj]
    exact mul_le_one₀ (norm_mode_le_one pos _) (norm_nonneg _) (norm_mode_le_one pos _)
  have f := fields_mode k hk α x (z := node n t) pos
  change (∫ ab, F ab ∂μ) = (damping _ _ n t : ℝ) at f
  have re : (∫ ab, (F ab).re ∂μ) = (∫ ab, F ab ∂μ).re := integral_re ii
  rw [f,Complex.ofReal_re] at re
  simpa only [F,pair_mode_real,μ] using re

private theorem density_integrable (j : ℕ) : Integrable (density (j+1)) := by
  simpa using weighted_density_integrable (j+1) 0 (Nat.succ_pos j)

/-- Fourier inversion after averaging the actual pair of independent sign fields.
The spatial exponent j+1 and the attenuation exponent n may be chosen independently. -/
theorem expected_kernel (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (j n : ℕ) :
    (∫ t : ℝ, density (j+1) t*damping (countRate k α) (productLaw (k-1) (by omega) x) n t) =
      ∫ ab, (fieldAmplitude ab.1 ab.2)^n *
        (4*(2*Real.cosh (fieldDifference ab/2))⁻¹^(j+1)/((j:ℝ)+1))
        ∂(fields k hk α x : Measure (Factor × Factor)) := by
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let V (ab : Factor × Factor) := (fieldAmplitude ab.1 ab.2)^n
  let f (t : ℝ) (ab : Factor × Factor) := density (j+1) t * (V ab * Real.cos (t*fieldDifference ab))
  have ii : Integrable (Function.uncurry f) (volume.prod μ) := by
    have hm : Measurable (Function.uncurry f) := by
      change Measurable (fun p : ℝ × (Factor × Factor) =>
        density (j+1) p.1*(V p.2 * Real.cos (p.1*fieldDifference p.2)))
      apply ((density_continuous _ (Nat.succ_pos j)).measurable.comp measurable_fst).mul
      unfold V fieldAmplitude fieldDifference
      fun_prop
    apply ((density_integrable j).comp_fst μ).mono' hm.aestronglyMeasurable
    apply ae_of_all
    rintro ⟨t,ab⟩
    dsimp [Function.uncurry,f]
    rw [abs_mul,abs_mul,abs_of_nonneg (density_nonneg _ _)]
    refine mul_le_of_le_one_right (density_nonneg _ _) (mul_le_one₀ ?_ (abs_nonneg _) ?_)
    · dsimp only [V]; rw [abs_of_nonneg (pow_nonneg (amp_pos _ _).le _)]
      exact pow_le_one₀ (amp_pos _ _).le (amp_le _ _)
    · exact Real.abs_cos_le_one _
  have sw := integral_integral_swap ii
  have left (t : ℝ) : (∫ ab, f t ab ∂μ) =
      density (j+1) t*damping (countRate k α) (productLaw (k-1) (by omega) x) n t := by
    dsimp [f,V,μ]; rw [integral_const_mul,fields_cos]
  have right (ab : Factor × Factor) : (∫ t : ℝ, f t ab) =
      V ab*(4*(2*Real.cosh (fieldDifference ab/2))⁻¹^(j+1)/((j:ℝ)+1)) := by
    rw [← positive_density_reconstruction,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by dsimp [f]; ring
  simpa only [left,right,V,μ] using sw

end SurveyPropagation.Fourier
