module
public import SPAnalysis.KernelIntegrals
import all SPAnalysis.KernelIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace SurveyPropagation.Fourier

private def kernel0 (y t : ℝ) := (2*density 2 t)*((Real.cos (t*y)-1)/t^2)
private def kernel1 (y t : ℝ) := (2*density 2 t)*(-Real.sin (t*y)/t)
private def kernel2 (y t : ℝ) := -(2*density 2 t)*Real.cos (t*y)

private theorem wcontinuous : Continuous (fun t => 2*density 2 t) :=
  continuous_const.mul (density_continuous 2 (by decide))

private theorem w_integ : Integrable (fun t => 2*density 2 t) := by
  simpa using (weighted_density_integrable 2 0 (by decide)).const_mul 2

private theorem bound0 (y t : ℝ) : |kernel0 y t| ≤ (2*density 2 t)*(y^2/2) := by
  have gw := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (density_nonneg 2 t)
  by_cases ht : t=0
  · subst t; simp [kernel0]; exact mul_nonneg gw (by positivity)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t*y)
  have h2 := Real.cos_le_one (t*y)
  dsimp only [kernel0]
  rw [abs_mul,abs_of_nonneg gw,abs_div,
    abs_of_nonneg (sq_nonneg t),abs_of_nonpos (sub_nonpos.mpr h2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (density_nonneg _ _))
  apply (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr
  linarith only [h1]

private theorem bound1 (y t : ℝ) : |kernel1 y t| ≤ (2*density 2 t)*|y| := by
  have gw := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (density_nonneg 2 t)
  by_cases ht : t=0
  · subst t; simp [kernel1]; exact mul_nonneg gw (abs_nonneg y)
  have h := Real.abs_sin_le_abs (x := t*y)
  dsimp only [kernel1]
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (density_nonneg _ _)),abs_div,abs_neg]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (density_nonneg _ _))
  simpa only [abs_mul,mul_comm |y|] using (div_le_iff₀ (abs_pos.mpr ht)).mpr (by simpa only [abs_mul,mul_comm |y|] using h)

private theorem ker0_meas (y : ℝ) : Measurable (kernel0 y) :=
  wcontinuous.measurable.mul (by fun_prop)

private theorem ker1_meas (y : ℝ) : Measurable (kernel1 y) :=
  wcontinuous.measurable.mul (by fun_prop)

private theorem ker2_meas (y : ℝ) : Measurable (kernel2 y) :=
  wcontinuous.neg.measurable.mul (by fun_prop)

private theorem int0 (y : ℝ) : Integrable (kernel0 y) :=
  (w_integ.mul_const (y^2/2)).mono' (ker0_meas y).aestronglyMeasurable (ae_of_all _ (bound0 y))

private theorem int1 (y : ℝ) : Integrable (kernel1 y) :=
  (w_integ.mul_const |y|).mono' (ker1_meas y).aestronglyMeasurable (ae_of_all _ (bound1 y))

private theorem nz_ae : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]

private theorem deriv0 (y : ℝ) : HasDerivAt (fun z => ∫ t, kernel0 z t) (∫ t, kernel1 y t) y := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall (fun z => (ker0_meas z).aestronglyMeasurable)) (int0 y) (ker1_meas y).aestronglyMeasurable ?_
    (w_integ.mul_const (|y|+1)) ?_).2
  · apply ae_of_all; intro t z hz
    have hz' : |z-y| < 1 := by simpa only [mem_ball,Real.dist_eq] using hz
    have zb : |z| ≤ |y|+1 := by linarith only [abs_sub_abs_le_abs_sub z y,hz']
    exact (bound1 z t).trans (mul_le_mul_of_nonneg_left zb (mul_nonneg (by norm_num) (density_nonneg _ _)))
  · filter_upwards [nz_ae] with t ht
    intro z _
    have df := (((((hasDerivAt_id z).const_mul t).cos.sub_const 1).div_const (t^2)).const_mul (2*density 2 t))
    convert! df using 1
    dsimp [kernel1]
    field_simp [ht]

private theorem deriv1 (y : ℝ) : HasDerivAt (fun z => ∫ t, kernel1 z t) (∫ t, kernel2 y t) y := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall (fun z => (ker1_meas z).aestronglyMeasurable)) (int1 y) (ker2_meas y).aestronglyMeasurable ?_
    w_integ ?_).2
  · apply ae_of_all; intro t z _
    change |-(2*density 2 t)*Real.cos (t*z)| ≤ 2*density 2 t
    rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) (density_nonneg _ _))]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (density_nonneg _ _)) (Real.abs_cos_le_one _)
  · filter_upwards [nz_ae] with t ht
    intro z _
    have df := (((((hasDerivAt_id z).const_mul t).sin.neg).div_const t).const_mul (2*density 2 t))
    convert! df using 1
    dsimp [kernel2]
    field_simp [ht]

private theorem int2 (y : ℝ) : (∫ t, kernel2 y t) = -(Real.cosh (y/2))⁻¹^2 := by
  have h := positive_density_reconstruction 1 y
  change (∫ t : ℝ, density 2 t*Real.cos (t*y)) = _ at h
  have eqn (t : ℝ) : kernel2 y t = -(2:ℝ)*(density 2 t*Real.cos (t*y)) := by dsimp [kernel2]; ring
  simp_rw [eqn]
  rw [integral_const_mul,h]
  push_cast; ring

private theorem from_derivative {f g : ℝ → ℝ} (d : ∀ y, HasDerivAt f (g y) y)
    (z : f 0=0) (h : ∀ y, g y=0) (y : ℝ) : f y=0 := by
  rw [←z]; exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv.trans (h u)) y 0

private theorem regularized_zero (y : ℝ) :
    (fun t : ℝ => density 0 t*(Real.cos (t*y)-1)) =ᵐ[volume] kernel0 y := by
  filter_upwards [nz_ae] with t ht
  have nn : node 0 t ≠ 0 := by intro e; have eqn := congrArg Complex.im e; simp [node,ht] at eqn
  have step := density_step 0 t nn
  norm_num at step
  dsimp only [kernel0]
  rw [step]; field_simp [ht]

theorem zero_density_integrable (y : ℝ) : Integrable (fun t : ℝ => density 0 t*(Real.cos (t*y)-1)) :=
  (int0 y).congr (regularized_zero y).symm

theorem zero_density_majorant (y t : ℝ) :
    |density 0 t*(Real.cos (t*y)-1)| ≤ density 2 t*y^2 := by
  by_cases ht : t=0
  · subst t; simpa only [zero_mul,Real.cos_zero,sub_self,mul_zero,abs_zero] using
      (mul_nonneg (density_nonneg 2 0) (sq_nonneg y))
  have hz : node 0 t ≠ 0 := by intro e; exact ht (by simpa [node] using congrArg Complex.im e)
  have step := density_step 0 t hz
  norm_num at step
  rw [abs_mul,abs_of_nonneg (density_nonneg _ _),abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),step]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t*y)) (density_nonneg 0 t)
  linarith only [h]

/-- The logarithmic mode at every field difference. The subtracted cosine
is essential at zero frequency. -/
theorem zero_density_reconstruction (y : ℝ) :
    (∫ t : ℝ, density 0 t*(Real.cos (t*y)-1)) = -4*Real.log (Real.cosh (y/2)) := by
  have tder (u : ℝ) : HasDerivAt (fun z : ℝ => Real.tanh (z/2))
      ((Real.cosh (u/2))⁻¹^2/2) u := by
    have id2 := (hasDerivAt_id u).div_const 2
    have a := (id2.sinh).div (id2.cosh) (Real.cosh_pos _).ne'
    convert! a using 1
    · funext z; exact Real.tanh_eq_sinh_div_cosh _
    · simp only [id_eq]
      field_simp
      exact (Real.cosh_sq_sub_sinh_sq _).symm
  have lder (u : ℝ) : HasDerivAt (fun z : ℝ => Real.log (Real.cosh (z/2)))
      (Real.tanh (u/2)/2) u := by
    have a := (((hasDerivAt_id u).div_const 2).cosh).log (Real.cosh_pos _).ne'
    convert! a using 1
    rw [Real.tanh_eq_sinh_div_cosh]; dsimp; ring
  have first (u : ℝ) : (∫ t, kernel1 u t)+2*Real.tanh (u/2)=0 := by
    have d (z : ℝ) := (deriv1 z).add ((tder z).const_mul 2)
    apply from_derivative d _ _ u
    · simp [kernel1]
    · intro z; rw [int2]; ring
  have second : (∫ t, kernel0 y t)+4*Real.log (Real.cosh (y/2))=0 := by
    have d (z : ℝ) := (deriv0 z).add ((lder z).const_mul 4)
    apply from_derivative d _ _ y
    · simp [kernel0]
    · intro z; linarith only [first z]
  have use : (∫ t : ℝ, density 0 t*(Real.cos (t*y)-1)) = ∫ t, kernel0 y t := by
    exact integral_congr_ae (regularized_zero y)
  linarith only [second,use]

end SurveyPropagation.Fourier
