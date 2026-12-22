module
public import MeasurePort
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
@[expose] public section

noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real

variable {f : ℝ → ℂ}

/-- First regularize the inverse transform at the origin. No assumption
on the L¹ norm of the transform is needed. -/
theorem gauss_limit (hf : Integrable f) (hc : ContinuousAt f 0) :
    Tendsto (fun c : ℝ => ∫ w : ℝ, cexp (-(c:ℂ)⁻¹ * (‖w‖:ℂ)^2) • 𝓕 f w)
      atTop (𝓝 (f 0)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf hc).congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with c (h : 0 < c)
  let g : ℝ → ℂ := fun v => cexp (-(c:ℂ)⁻¹ * (‖v‖:ℂ)^2 + 2 * π * I * ↑⟪(0:ℝ),v⟫)
  have hg : Integrable g :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have e : (∫ w, 𝓕 g w • f w) = ∫ w, g w • 𝓕 f w := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg hf)
  calc
    _ = ∫ w, 𝓕 g w • f w := by
      congr with w
      dsimp only [g]
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      simp only [div_inv_eq_mul,inv_inv]
      ring_nf
    _ = _ := by rw [e]; simp [g]

theorem ft_continuous (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf

theorem ft_bound (f : ℝ → ℂ) (w : ℝ) : ‖𝓕 f w‖ ≤ ∫ x, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) f w

private theorem finite_limit {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {F : ℕ → ℝ → ℝ} (hm : ∀ n, Continuous (F n)) (hp : ∀ n x, 0 ≤ F n x)
    (hi : ∀ n, Integrable (F n)) (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    {a : ℝ} (hl : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 a)) : Integrable g := by
  have H := lintegral_liminf_le (u:=atTop) (μ:=volume) (f:=fun n x => ENNReal.ofReal (F n x))
    (fun n => (hm n).measurable.ennreal_ofReal)
  have e (x : ℝ) := (ENNReal.tendsto_ofReal (ht x)).liminf_eq
  have eq (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))
  simp_rw [e,← eq] at H
  rw [(ENNReal.tendsto_ofReal hl).liminf_eq] at H
  refine ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_norm g).2 ?_⟩
  simp_rw [Real.norm_eq_abs,fun x => abs_of_nonneg (hn x)]
  exact H.trans_lt ENNReal.ofReal_lt_top

/-- For a nonnegative Fourier transform continuity at zero forces
absolute integrability, by Gaussian regularization and Fatou's lemma. -/
theorem ft_integrable (hf : Integrable f) (hc : ContinuousAt f 0)
    (h : ∀ x, 𝓕 f x = (‖𝓕 f x‖:ℂ)) : Integrable (𝓕 f) := by
  let c (n : ℕ) := (n:ℝ)+1
  have cp (n : ℕ) : 0 < c n := by unfold c; positivity
  have ct : Tendsto c atTop atTop := tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let F (n : ℕ) (x : ℝ) := Real.exp (-(c n)⁻¹ * x^2) * ‖𝓕 f x‖
  have hg := ft_continuous hf
  have hF (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have hi (n : ℕ) : Integrable (F n) := by
    simp only [F,mul_comm (Real.exp _)]
    exact (integrable_exp_neg_mul_sq (inv_pos.mpr (cp n))).mulByBounded
      hg.norm.aestronglyMeasurable ⟨_,fun x => by simpa using ft_bound f x⟩
  have ht (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 ‖𝓕 f x‖) := by
    simpa [F] using (((tendsto_inv_atTop_zero.comp ct).neg.mul_const (x^2)).rexp.mul_const ‖𝓕 f x‖)
  have hl : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (f 0).re) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp ((gauss_limit hf hc).comp ct)).congr'
    filter_upwards with n
    change (∫ x, cexp (-(c n:ℂ)⁻¹ * (‖x‖:ℂ)^2) • 𝓕 f x).re = _
    have eq (x : ℝ) : cexp (-(c n:ℂ)⁻¹ * (‖x‖:ℂ)^2) • 𝓕 f x = ↑(F n x) := by
      rw [smul_eq_mul,h]
      simp only [F,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_inv,
        ← Complex.ofReal_pow,Real.norm_eq_abs,sq_abs]
    simp_rw [eq]
    exact congrArg Complex.re (integral_ofReal (𝕜:=ℂ) (μ:=volume) (f:=F n))
  exact (finite_limit hg.norm (fun _ => norm_nonneg _) hF
    (fun n x => by dsimp [F]; positivity) hi ht hl).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun _ => le_rfl)

end Stationarity.PoissonMix.Inversion
