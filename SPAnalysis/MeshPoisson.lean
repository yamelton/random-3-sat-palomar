module
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Complex Asymptotics
open scoped FourierTransform Topology BigOperators
namespace SurveyPropagation.Fourier

def phase (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

private theorem phase_cosine (f : ℝ → ℝ) (fi : Integrable f) (even : ∀ t, f (-t)=f t) (w : ℝ) :
    (∫ t : ℝ, phase (t*w)*(f t:ℂ)) = Complex.ofReal (∫ t : ℝ, Real.cos (t*w)*f t) := by
  let h (t : ℝ) := phase (t*w)*(f t:ℂ)
  have ph : Continuous (fun t : ℝ => phase (t*w)) := by unfold phase; fun_prop
  have hi : Integrable h := by
    apply fi.norm.mono' (ph.aestronglyMeasurable.mul fi.ofReal.aestronglyMeasurable)
    filter_upwards [] with t
    change ‖phase (t*w)*(f t:ℂ)‖ ≤ ‖f t‖
    rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]
  have real_part (t : ℝ) : (h t).re = Real.cos (t*w)*f t := by
    simp [h,phase,Complex.mul_re,Complex.exp_re]
  have odd_part (t : ℝ) : (h (-t)).im = -(h t).im := by
    simp [h,phase,even,Complex.mul_im,Complex.exp_im,neg_mul]
  have odd : ∫ t : ℝ, (h t).im = 0 := by
    have eqn := integral_neg_eq_self (fun t : ℝ => (h t).im) (μ:=volume)
    simp_rw [odd_part,integral_neg] at eqn
    linarith
  apply Complex.ext
  · exact (integral_re hi).symm.trans (integral_congr_ae (ae_of_all _ real_part))
  · exact (integral_im hi).symm.trans odd

def modulatedGrid (f : ℝ → ℝ) (D z t : ℝ) : ℂ := phase ((t/D)*z)*(f (t/D):ℂ)

theorem grid_transform (f : ℝ → ℝ) (fi : Integrable f) (even : ∀ t, f (-t)=f t)
    {D : ℝ} (d : 0<D) (z w : ℝ) :
    𝓕 (modulatedGrid f D z) w = (D:ℂ)*Complex.ofReal (∫ t : ℝ, Real.cos (t*(z-2*Real.pi*D*w))*f t) := by
  rw [Real.fourierIntegral_eq']
  let h (t : ℝ) := phase (t*(z-2*Real.pi*D*w))*(f t:ℂ)
  have eqn (t : ℝ) : Complex.exp ((↑(-2*Real.pi*inner ℝ t w):ℂ)*Complex.I) • modulatedGrid f D z t =
      h (t*D⁻¹) := by
    rw [show inner ℝ t w = w*t from rfl]
    simp only [modulatedGrid,smul_eq_mul,phase,h,←mul_assoc,←Complex.exp_add,div_eq_mul_inv]
    congr 2
    push_cast
    field_simp [d.ne']
    <;> ring
  simp_rw [eqn]
  rw [Measure.integral_comp_inv_mul_right,abs_of_pos d,Complex.real_smul]
  change _*(∫ t : ℝ, phase (t*(z-2*Real.pi*D*w))*(f t:ℂ))=_
  rw [phase_cosine f fi even]

end SurveyPropagation.Fourier
