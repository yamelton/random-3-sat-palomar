module
public import SPAnalysis.FieldAttenuation
import all SPAnalysis.FieldAttenuation
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal

namespace SurveyPropagation.Fourier

private theorem gaussian_cos (s : ℝ≥0) (t : ℝ) :
    (∫ x : ℝ, Real.cos (t*(2*x)) ∂gaussianReal 0 s) = Real.exp (-(2*(s:ℝ))*t^2) := by
  let μ := gaussianReal 0 s
  let h (x : ℝ) := Complex.exp ((((2*t*x:ℝ):ℂ))*Complex.I)
  have it : Integrable h μ := (integrable_const (μ := μ) (1:ℝ)).mono'
    (show Measurable h by dsimp [h]; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have e := charFun_gaussianReal (μ := 0) (v := s) (2*t)
  rw [charFun_apply_real] at e
  have e' : (∫ x, h x ∂μ) = (Real.exp (-(2*(s:ℝ))*t^2):ℂ) := by
    simpa only [h,μ,Complex.ofReal_mul,Complex.ofReal_ofNat,zero_mul,mul_zero,zero_sub,
      Complex.ofReal_zero,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow] using
      (e.trans (by congr 1; push_cast; ring))
  have eqn (x : ℝ) : (h x).re=Real.cos (t*(2*x)) := by
    dsimp [h]
    rw [Complex.exp_re]
    simp [mul_assoc,mul_comm,mul_left_comm]
  have re : (∫ x : ℝ, (h x).re ∂μ) = (∫ x, h x ∂μ).re := integral_re it
  simpa only [eqn,e',Complex.ofReal_re,μ] using re

private theorem gaussian_kernel (s : ℝ≥0) :
    2*(∫ t : ℝ, density 2 t*Real.exp (-(2*(s:ℝ))*t^2)) =
      ∫ x : ℝ, (Real.cosh x)⁻¹^2 ∂gaussianReal 0 s := by
  let μ := gaussianReal 0 s
  let f (t x : ℝ) := density 2 t*Real.cos (t*(2*x))
  have den : Integrable (density 2) := by simpa using weighted_density_integrable 2 0 (by decide)
  have hm : Measurable (Function.uncurry f) :=
    ((density_continuous 2 (by decide)).measurable.comp measurable_fst).mul (by fun_prop)
  have it : Integrable (Function.uncurry f) (volume.prod μ) := by
    apply (den.comp_fst μ).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun ⟨t,x⟩ => by
      change |density 2 t*Real.cos (t*(2*x))| ≤ density 2 t
      rw [abs_mul,abs_of_nonneg (density_nonneg _ _)]; exact mul_le_of_le_one_right (density_nonneg _ _) (Real.abs_cos_le_one _)
  have right (x : ℝ) : (∫ t : ℝ, f t x) = (Real.cosh x)⁻¹^2/2 := by
    have e := positive_density_reconstruction 1 (2*x)
    change (∫ t : ℝ, f t x) = _ at e
    rw [show 2*x/2=x by ring] at e
    convert e using 1 <;> norm_num [mul_inv_rev,mul_pow] <;> ring
  have left (t : ℝ) : (∫ x, f t x ∂μ) = density 2 t*Real.exp (-(2*(s:ℝ))*t^2) := by
    dsimp [f,μ]; rw [integral_const_mul,gaussian_cos]
  have eqn := integral_integral_swap it
  simp only [left,right,integral_div,μ] at eqn
  linarith only [eqn]

/-- A Gaussian with variance s compares to half the log-field difference
whenever twice s dominates the Poisson rate times the warning's second log moment. -/
theorem gaussian_spread_lower (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (hx : finiteInverse x)
    (s : ℝ≥0) (cap : (countRate k α:ℝ)*
      (∫ p, (logCost p)^2 ∂(productLaw (k-1) (by omega) x : Measure Message)) ≤ 2*(s:ℝ)) :
    (∫ z : ℝ, (Real.cosh z)⁻¹^2 ∂gaussianReal 0 s) ≤
      1-∫ ab, fieldSpread ab.1 ab.2 ∂(fields k hk α x : Measure (Factor × Factor)) := by
  let w := productLaw (k-1) (by omega) x
  let D := damping (countRate k α) w 0
  let G (t : ℝ) := Real.exp (-(2*(s:ℝ))*t^2)
  let μ := (fields k hk α x : Measure (Factor × Factor))
  have mg : Measurable G := by dsimp [G]; fun_prop
  have md : Measurable D := by
    have eqn (t : ℝ) : D t = ∫ ab, Real.cos (t*fieldDifference ab) ∂μ := by
      simpa [D,μ,w] using (fields_cos k hk α x 0 t).symm
    simp_rw [funext eqn]
    have joint : Measurable (fun p : ℝ × (Factor × Factor) => Real.cos (p.1*fieldDifference p.2)) := by
      unfold fieldDifference; fun_prop
    exact joint.stronglyMeasurable.integral_prod_right'.measurable
  have den : Integrable (density 2) := by simpa using weighted_density_integrable 2 0 (by decide)
  have integr {F : ℝ → ℝ} (mf : Measurable F) (bd : ∀ t, 0 ≤ F t ∧ F t ≤ 1) :
      Integrable (fun t => density 2 t*F t) := by
    apply den.mono' (((density_continuous 2 (by decide)).measurable.mul mf).aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      erw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_nonneg _ _) (bd t).1)]
      exact mul_le_of_le_one_right (density_nonneg _ _) (bd t).2
  have ig := integr mg (fun t => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg s.coe_nonneg (sq_nonneg t)])⟩)
  have id := integr md (fun t => ⟨(damping_frequency _ _ _ _).1.le,damping_le_one _ _ _ _⟩)
  have comp (t : ℝ) : G t ≤ D t := by
    have e := mul_le_mul_of_nonneg_right cap (sq_nonneg t)
    have cmp : -(2*(s:ℝ))*t^2 ≤ -((countRate k α:ℝ)*∫ p, (logCost p)^2 ∂(w : Measure Message))*t^2 := by
      change _ ≤ _ at e
      dsimp only [w]
      linarith only [e]
    exact (Real.exp_le_exp.mpr cmp).trans
      (damping_gaussian_lower _ w (finiteInverse_productLaw _ _ x hx) t)
  have le := integral_mono ig id (fun t => mul_le_mul_of_nonneg_left (comp t) (density_nonneg _ _))
  rw [←gaussian_kernel,expected_fieldSpread]
  change 2*(∫ t, density 2 t*G t) ≤ 2*(∫ t, density 2 t*D t)
  linarith only [le]

end SurveyPropagation.Fourier

