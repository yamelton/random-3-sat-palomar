module
public import SPAnalysis.ResponseVector
import all SPAnalysis.ResponseVector
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

/-- At frequency (0,t), the real part of the (j+1)-st binomial coefficient is
t² times the first polynomial, and its imaginary part is t times the second. -/
def zeroPolynomials : ℕ → ℝ[X] × ℝ[X]
  | 0 => (0,-1)
  | j+1 =>
    let z := zeroPolynomials j
    let h : ℝ := (j:ℝ)+1
    (C (h+1)⁻¹*(C h*z.1+z.2), C (h+1)⁻¹*(C h*z.2-X^2*z.1))

theorem zero_coefficient (j : ℕ) (t : ℝ) :
    coefficient (node 0 t) (j+1) =
      ⟨t^2*((zeroPolynomials j).1.eval t),t*((zeroPolynomials j).2.eval t)⟩ := by
  induction j with
  | zero => apply Complex.ext <;> simp [coefficient,node,zeroPolynomials]
  | succ j ih =>
    rw [coefficient,ih]
    apply Complex.ext
    all_goals
      simp only [zeroPolynomials,eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X,Nat.cast_succ]
      rw [show ((j:ℂ)+1+1)=(((j:ℝ)+1+1:ℝ):ℂ) by push_cast; ring]
      simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,
        Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,
        Complex.one_re,Complex.one_im,node,Nat.cast_zero,zero_div]
      ring

private theorem polynomial_density_int (P : ℝ[X]) :
    Integrable (fun t : ℝ => P.eval t*density 2 t) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa only [eval_add,add_mul] using! hf.add hg
  | monomial i c =>
    simp only [eval_monomial]
    simpa only [mul_assoc] using (moment_density_integrable 2 i (by decide)).const_mul c

theorem zero_coefficient_density_ae (j : ℕ) :
    (fun t : ℝ => density 0 t*(coefficient (node 0 t) (j+1)).re) =ᵐ[volume]
      (fun t => 2*((zeroPolynomials j).1.eval t*density 2 t)) := by
  have ae : ∀ᵐ t : ℝ, t≠0 := by simp [ae_iff]
  filter_upwards [ae] with t ht
  have nz : node 0 t ≠ 0 := by intro e; exact ht (by simpa [node] using congrArg Complex.im e)
  have step := density_step 0 t nz
  norm_num at step
  rw [step,zero_coefficient]; dsimp only; ring

theorem zero_coefficient_integrable (j : ℕ) :
    Integrable (fun t : ℝ => density 0 t*(coefficient (node 0 t) (j+1)).re) :=
  ((polynomial_density_int (zeroPolynomials j).1).const_mul 2).congr (zero_coefficient_density_ae j).symm

/-- The removable zero-frequency value has the harmonic number from the
certificate, including its sign and the whole-line density normalization. -/
theorem zero_polynomial_at_origin (j : ℕ) :
    (zeroPolynomials j).1.eval 0 = -(∑ i ∈ Finset.range j, ((i:ℝ)+1)⁻¹)/((j:ℝ)+1) ∧
    (zeroPolynomials j).2.eval 0 = -1/((j:ℝ)+1) := by
  induction j with
  | zero => simp [zeroPolynomials]
  | succ j ih =>
    simp only [zeroPolynomials,eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),
      zero_mul,sub_zero,ih.1,ih.2,Finset.sum_range_succ,Nat.cast_succ]
    constructor <;> field_simp <;> ring

end SurveyPropagation.Fourier
