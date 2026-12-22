module
public import ThreeSat.Mesh.Canonical
import all ThreeSat.Mesh.Canonical
@[expose] public section


/-! Initial values and recurrence on the half integer lattice.
All sampled values reduce to two hyperbolic functions. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Weights

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open Complex (I)

open ThreeSat.Spectrum ThreeSat.Mesh


theorem norm_gamma (z : ℂ) :
    (↑(‖Complex.Gamma z‖^2):ℂ) = Complex.Gamma z * Complex.Gamma (conj z) := by
  rw [Complex.Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem initial_even (t : ℝ) :
    density 0 t = 1/(2*cosh (π*t)) := by
  have hh : conj (arg 0 t) = 1 - arg 0 t := by simp [arg,ab,map_ofNat]; ring
  have he : Complex.sin (π*arg 0 t) = (↑(cosh (π*t)):ℂ) := by
    rw [show (π:ℂ)*arg 0 t = π/2 - -(↑(π*t:ℝ)*I) by
      unfold arg ab; push_cast; ring,Complex.sin_pi_div_two_sub,Complex.cos_neg,
      Complex.cos_mul_I,Complex.ofReal_cosh]
  apply Complex.ofReal_injective
  rw [density,Complex.ofReal_div,norm_gamma,hh,Complex.Gamma_mul_Gamma_one_sub,he,den]
  push_cast
  field_simp [Real.pi_ne_zero,Real.cosh_pos]
  <;> ring

theorem initial_odd (t : ℝ) (ht : t ≠ 0) :
    density 1 t = t/(2*sinh (π*t)) := by
  let z := (t:ℂ)*I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have ha : arg 1 t = z+1 := by unfold z arg ab; push_cast; ring
  have hh : conj (arg 1 t) = 1-z := by rw [ha]; simp [z]; ring
  have he : Complex.sin (π*z) = ↑(sinh (π*t))*I := by
    rw [Complex.ofReal_sinh,← Complex.sin_mul_I,show (π:ℂ)*z = ↑(π*t:ℝ)*I by push_cast; unfold z; ring]
  apply Complex.ofReal_injective
  rw [density,Complex.ofReal_div,norm_gamma,hh,ha,Complex.Gamma_add_one z hz,mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub,he,den]
  unfold z
  push_cast
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  <;> ring

theorem density_step (n : ℕ) (t : ℝ) :
    density (n+2) t = density n t * ((ab n)^2+t^2)/(((n:ℝ)+1)*(n+2)) := by
  have hz : arg n t ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    rw [arg_re,Complex.ofReal_im,sub_zero,Complex.zero_re] at hh
    linarith only [ab_lower n,hh]
  have ha : arg (n+2) t = arg n t+1 := by unfold arg ab; push_cast; ring
  have hh : ‖arg n t‖^2=(ab n)^2+t^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,arg_re,arg_im,Complex.ofReal_im,
      Complex.ofReal_re]; ring
  rw [density,ha,Complex.Gamma_add_one _ hz,norm_mul,mul_pow,hh,density,den,den,
    Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

end ThreeSat.Weights
