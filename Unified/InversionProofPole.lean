module
public import Unified.InversionProofLowSum
import all Unified.InversionProofLowSum
@[expose] public section


/-! Calculate the two primitives of the frequency character without
ever using the divergent zeroth moment of the mode-one weight. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def once (x s : ℝ) : ℂ := (phase x s - 1) / (↑s * I)
def twice (x s : ℝ) : ℂ := (phase x s - 1 - ↑x * ↑s * I) / (↑s * I)^2

theorem phase_deriv (s x : ℝ) :
    HasDerivAt (fun t => phase t s) (phase x s * (↑s * I)) x := by
  simpa only [phase,id_eq,Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id x).ofReal_comp.mul_const (s:ℂ)).mul_const I).cexp

theorem once_deriv (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t => once t s) (phase x s) x := by
  have h : (s:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hs) I_ne_zero
  simpa only [once,mul_div_cancel_right₀ _ h] using
    (((phase_deriv s x).sub_const 1).div_const (↑s * I))

theorem twice_deriv (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t => twice t s) (once x s) x := by
  have h : (s:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hs) I_ne_zero
  have e : (phase x s * (↑s * I) - ↑(1:ℝ) * ↑s * I) / (↑s * I)^2 = once x s := by
    rw [Complex.ofReal_one,one_mul,← sub_one_mul,sq,mul_div_mul_right _ _ h,once]
  rw [← e]
  exact (((phase_deriv s x).sub_const 1).sub
    (((hasDerivAt_id x).ofReal_comp.mul_const (s:ℂ)).mul_const I)).div_const _

theorem first_primitive (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (∫ t in (0:ℝ)..x, phase t s) = once x s := by
  have hc : Continuous (fun t => phase t s) := by unfold phase; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => once_deriv t hs) (hc.intervalIntegrable _ _)]
  simp [once,phase]

theorem second_primitive (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (∫ t in (0:ℝ)..x, once t s) = twice x s := by
  have hc : Continuous (fun t => once t s) := by unfold once phase; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => twice_deriv t hs) (hc.intervalIntegrable _ _)]
  simp [twice,phase]

theorem once_bound (x s : ℝ) : ‖once x s‖ ≤ |x| := by
  by_cases hs : s = 0
  · simp [once,hs]
  rw [← first_primitive x hs]
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => phase t s) (a:=0) (b:=x) (C:=1) (fun t _ => (phase_norm t s).le))

theorem exchange (F : ℝ → ℝ → ℂ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ t s, ‖F t s‖ ≤ 1+|t|) (x : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun s => ∫ t in (0:ℝ)..x, F t s) μ ∧
    (∫ s, ∫ t in (0:ℝ)..x, F t s ∂volume ∂μ) =
      ∫ t in (0:ℝ)..x, ∫ s, F t s ∂μ := by
  have h (a b : ℝ) : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod μ) := by
    have hc : Continuous (fun t : ℝ => 1+|t|) := by fun_prop
    have ht : IntegrableOn (fun t : ℝ => 1+|t|) (Ioc a b) :=
      (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact (ht.mul_prod (integrable_const 1)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun p => by simp only [Function.uncurry,mul_one]; exact hb _ _)
  have ih := (h 0 x).integral_prod_right
  have jh := (h x 0).integral_prod_right
  refine ⟨ih.sub jh,?_⟩
  simp only [intervalIntegral,Function.uncurry_apply_pair] at ih jh ⊢
  rw [integral_sub ih jh,← integral_integral_swap (h 0 x),← integral_integral_swap (h x 0)]

end Stationarity.PoissonMix.Inversion
