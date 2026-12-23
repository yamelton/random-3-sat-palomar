module
public import Unified.InversionProofPole
import all Unified.InversionProofPole
@[expose] public section

/-! Average the primitives. The first is a shifted logistic, and the
second is log cosh, including for negative log-ratios. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def slope (x : ℝ) := Real.exp x / (Real.exp x + 1) - 1/2
def shape (x : ℝ) := soft x - x/2 - Real.log 2

theorem slope_deriv (x : ℝ) : HasDerivAt slope (phi x ^ 2) x := by
  have ha := Real.hasDerivAt_exp x
  have h : Real.exp x + 1 ≠ 0 := by positivity
  convert! ((ha.div (ha.add_const 1) h).sub_const (1/2)) using 1
  unfold phi
  rw [div_pow,sq (Real.exp _),← Real.exp_add,add_halves]
  ring

theorem shape_deriv (x : ℝ) : HasDerivAt shape (slope x) x := by
  exact ((soft_deriv x).sub ((hasDerivAt_id x).div_const 2)).sub_const _

theorem slope_integral (x : ℝ) : (∫ t in (0:ℝ)..x, phi t ^ 2) = slope x := by
  have hc : Continuous phi := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun _ => ne_of_gt (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => slope_deriv t)
    ((hc.pow 2).intervalIntegrable _ _)]
  norm_num [slope]

theorem shape_integral (x : ℝ) : (∫ t in (0:ℝ)..x, slope t) = shape x := by
  have hc : Continuous slope := continuous_iff_continuousAt.mpr fun t =>
    (slope_deriv t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => shape_deriv t)
    (hc.intervalIntegrable _ _)]
  norm_num [shape,soft]

theorem nz : ∀ᵐ s ∂freq 1, s ≠ 0 := by
  rw [ae_iff]
  simp

theorem once_sum (x : ℝ) : (∫ s, once x s ∂freq 1) = ↑(slope x) := by
  have h := (exchange phase
    (by apply Continuous.measurable; unfold Function.uncurry phase; fun_prop)
    (fun t s => by rw [phase_norm]; exact le_add_of_nonneg_right (abs_nonneg _)) x (freq 1)).2
  have e : (fun s => ∫ t in (0:ℝ)..x, phase t s) =ᵐ[freq 1] once x :=
    nz.mono fun _ hs => first_primitive x hs
  have ht (t : ℝ) : (∫ s, phase t s ∂freq 1) = ↑(phi t ^ 2) := by
    rw [Complex.ofReal_pow]
    rw [← show charFun (freq 1) t = ∫ s, phase t s ∂freq 1 from charFun_apply_real _,freq_char]
  rw [← integral_congr_ae e,h]
  simp_rw [ht]
  rw [intervalIntegral.integral_ofReal,slope_integral]

theorem twice_sum (x : ℝ) :
    Integrable (twice x) (freq 1) ∧ (∫ s, twice x s ∂freq 1) = ↑(shape x) := by
  obtain ⟨hi,h⟩ := exchange once
    (by unfold Function.uncurry once phase; fun_prop)
    (fun t s => (once_bound t s).trans (le_add_of_nonneg_left zero_le_one)) x (freq 1)
  have e : (fun s => ∫ t in (0:ℝ)..x, once t s) =ᵐ[freq 1] twice x :=
    nz.mono fun _ hs => second_primitive x hs
  refine ⟨hi.congr e,?_⟩
  rw [← integral_congr_ae e,h]
  simp_rw [once_sum]
  rw [intervalIntegral.integral_ofReal,shape_integral]

end Stationarity.PoissonMix.Inversion
