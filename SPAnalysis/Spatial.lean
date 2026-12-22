module
public import SPAnalysis.Kernels
import all SPAnalysis.Kernels
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.JacobianOneDim
@[expose] public section


noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators ComplexConjugate

namespace SurveyPropagation.Fourier

private theorem log_sigmoid (u : ℝ) : Real.log (Real.sigmoid u) =
    u/2-Real.log (2*Real.cosh (u/2)) := by
  have h : Real.sigmoid u*(2*Real.cosh (u/2))=Real.exp (u/2) := by
    rw [Real.sigmoid_def,Real.cosh_eq]
    have hx : 0 < 1+Real.exp (-u) := by positivity
    field_simp [hx.ne']
    rw [show -(u/2) = u/2 + (-u) by ring, Real.exp_add]
    ring
  have hp : 0 < 2*Real.cosh (u/2) := by positivity
  have hh := congrArg Real.log h
  rw [Real.log_mul (Real.sigmoid_pos _).ne' hp.ne', Real.log_exp] at hh
  linarith

private theorem beta_pullback (n : ℕ) (t u : ℝ) :
    let s := Real.sigmoid u
    let z := node n t
    (s*(1-s)) • ((s:ℂ)^(z-1)*(1-(s:ℂ))^(conj z-1)) =
      ((2*Real.cosh (u/2))⁻¹ : ℝ)^n * Complex.exp (((t*u:ℝ):ℂ)*I) := by
  let s := Real.sigmoid u
  let z := node n t
  let C := 2*Real.cosh (u/2)
  have hp := Real.sigmoid_pos u
  have hn := sub_pos.mpr (Real.sigmoid_lt_one u)
  have hc : 0 < C := by dsimp [C]; positivity
  have l₁ : Real.log s = u/2 - Real.log C := log_sigmoid u
  have l₂ : Real.log (1-s) = -(u/2)-Real.log C := by
    have h := log_sigmoid (-u)
    rw [Real.sigmoid_neg, neg_div,Real.cosh_neg] at h
    exact h
  have shift (a : ℝ) (ha : 0 < a) (v : ℂ) : (a:ℂ)*(a:ℂ)^(v-1) =
      Complex.exp ((Real.log a:ℂ)*v) := by
    have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
    calc (a:ℂ)*(a:ℂ)^(v-1) = (a:ℂ)^(1:ℂ)*(a:ℂ)^(v-1) := by rw [Complex.cpow_one]
         _ = (a:ℂ)^v := by rw [← Complex.cpow_add _ _ ha',show (1:ℂ)+(v-1)=v by ring]
         _ = _ := by rw [Complex.cpow_def_of_ne_zero ha' _, ← Complex.ofReal_log ha.le]
  change (s*(1-s)) • ((s:ℂ)^(z-1)*(1-(s:ℂ))^(conj z-1)) = _
  rw [Complex.real_smul,Complex.ofReal_mul]
  have hzero : ((1-s:ℝ):ℂ) = 1-(s:ℂ) := by push_cast; rfl
  rw [← hzero,show ((s:ℂ)*((1-s:ℝ):ℂ))*((s:ℂ)^(z-1)*((1-s:ℝ):ℂ)^(conj z-1)) =
    ((s:ℂ)*(s:ℂ)^(z-1))*(((1-s:ℝ):ℂ)*((1-s:ℝ):ℂ)^(conj z-1)) by ring,
    shift s hp z,shift (1-s) hn (conj z),← Complex.exp_add,l₁,l₂]
  change _ = ((C⁻¹:ℝ):ℂ)^n * _
  rw [show C⁻¹ = Real.exp (-Real.log C) by rw [Real.exp_neg,Real.exp_log hc],
    Complex.ofReal_exp,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,z,node] <;> ring

/-- Positive-mode Fourier transform in the paper's (unnormalized)
angular frequency convention. The even spatial amplitude permits either
sign of the frequency by reflection. -/
theorem positive_mode_transform (m : ℕ) (t : ℝ) :
    (∫ u : ℝ, ((((2*Real.cosh (u/2))⁻¹:ℝ):ℂ)^(m+1)*
      Complex.exp (((t*u:ℝ):ℂ)*I))/((m:ℂ)+1)) =
      ((Real.pi:ℂ)/2)*(density (m+1) t:ℂ) := by
  let z := node (m+1) t
  let f (s : ℝ) := (s:ℂ)^(z-1)*(1-(s:ℂ))^(conj z-1)
  have changeVar := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_sigmoid u).hasDerivWithinAt) (Real.sigmoid_monotone.monotoneOn _) f
  rw [Set.image_univ, Real.range_sigmoid, setIntegral_univ] at changeVar
  have beta : betaIntegral z (conj z) = ∫ u : ℝ,
      (((2*Real.cosh (u/2))⁻¹:ℝ):ℂ)^(m+1)*Complex.exp (((t*u:ℝ):ℂ)*I) := by
    unfold betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
    change (∫ x in Ioo 0 1, f x) = _
    rw [changeVar]
    apply integral_congr_ae
    exact ae_of_all _ (fun u => beta_pullback (m+1) t u)
  rw [integral_div,← beta,beta_density]
  have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [z]
  field_simp [hn,hp]

end SurveyPropagation.Fourier
