module
public import Unified.InversionProofSeries
import all Unified.InversionProofSeries
@[expose] public section


/-! The zeroth coefficient is a pair of conjugate one-sided primitives.
The unnormalized Fourier kernel gives the derivative of log(1+exp x). -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def offset (s : ℝ) : ℂ := 1/2 + ↑s * I
def halfLine (x s : ℝ) : ℂ := cexp (offset s * ↑x)
def soft (x : ℝ) := Real.log (Real.exp x + 1)

theorem offset_pos (s : ℝ) : 0 < (offset s).re := by
  simp [offset]

theorem half_eq (x s : ℝ) : halfLine x s = ↑(Real.exp (x/2)) * phase x s := by
  rw [halfLine,offset,phase,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem soft_deriv (x : ℝ) : HasDerivAt soft (Real.exp x / (Real.exp x + 1)) x :=
  ((Real.hasDerivAt_exp x).add_const 1).log (by dsimp; positivity)

theorem soft_int (x : ℝ) :
    (∫ t in Iic x, Real.exp t / (Real.exp t + 1)) = soft x := by
  have H := integrableOn_exp_Iic x
  have hi : IntegrableOn (fun t => Real.exp t / (Real.exp t + 1)) (Iic x) := by
    refine H.mono' ((Real.continuous_exp.div (Real.continuous_exp.add continuous_const)
      (fun x => ne_of_gt (add_pos (Real.exp_pos x) zero_lt_one))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_left (Real.exp_pos _).le)
  have ht : Tendsto soft atBot (𝓝 0) := by
    simpa [soft] using! (Real.tendsto_exp_atBot.add_const 1).log (by norm_num)
  simpa only [sub_zero] using
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => soft_deriv t) hi ht

theorem half_line_sum (x : ℝ) :
    Integrable (fun s => halfLine x s / offset s) seed ∧
    (∫ s, halfLine x s / offset s ∂seed) = ↑(soft x) := by
  have ht : Integrable (fun t => Real.exp (t/2)) (volume.restrict (Iic x)) := by
    simpa only [one_div,inv_mul_eq_div] using!
      integrableOn_exp_mul_Iic (a:=1/2) (by norm_num) x
  have hint : Integrable (Function.uncurry halfLine)
      ((volume.restrict (Iic x)).prod seed) := by
    refine (ht.mul_prod (integrable_const 1)).mono'
      (by apply Continuous.aestronglyMeasurable; unfold Function.uncurry halfLine offset; fun_prop)
      (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry,half_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),phase_norm,le_refl]
  have h (s : ℝ) : (∫ t in Iic x, halfLine t s) = halfLine x s / offset s :=
    integral_exp_mul_complex_Iic (offset_pos s) x
  have j (t : ℝ) : (∫ s, halfLine t s ∂seed) = ↑(Real.exp t / (Real.exp t + 1)) := by
    have H := seed_char t
    rw [charFun_apply_real] at H
    simp_rw [half_eq,phase]
    rw [integral_const_mul,H,signal,phi,← Complex.ofReal_mul,← mul_div_assoc,← Real.exp_add,
      add_halves]
  simp_rw [← h]
  refine ⟨hint.integral_prod_right,?_⟩
  rw [← integral_integral_swap hint]
  simp_rw [j]
  exact (integral_ofReal (μ:=volume.restrict (Iic x)) (𝕜:=ℂ)
    (f:=fun t => Real.exp t / (Real.exp t + 1))).trans (congrArg (fun r : ℝ => (r:ℂ)) (soft_int x))

theorem primitive (x : ℝ) :
    Integrable (fun s => phase x s / offset s) seed ∧
    (∫ s, phase x s / offset s ∂seed) = ↑(soft x / Real.exp (x/2)) := by
  have h (s : ℝ) : phase x s / offset s =
      (halfLine x s / offset s) / ↑(Real.exp (x/2)) := by
    rw [half_eq]
    have he : (Real.exp (x/2):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rw [div_right_comm, mul_div_cancel_left₀ _ he]
  obtain ⟨hi,he⟩ := half_line_sum x
  simp_rw [h]
  exact ⟨hi.div_const _,by rw [integral_div,he,Complex.ofReal_div]⟩

end Stationarity.PoissonMix.Inversion
