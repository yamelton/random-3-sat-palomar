module
public import SPAnalysis.SignLog
import all SPAnalysis.SignLog
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

/-- The exponential moment controlling all translated copies in the
frequency mesh is evaluated under the actual pair of Poisson fields. -/
theorem field_cosh_mean (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    let μ := (Response.pairLaw ρ w : Measure Pair)
    Integrable (fun z : Pair => Real.cosh (fieldDifference z)) μ ∧
    (∫ z, Real.cosh (fieldDifference z) ∂μ)=Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message)) := by
  let ν := (signLaw ρ w : Measure Factor)
  let A (a : Factor) := (a:ℝ)
  let B (a : Factor) := (a:ℝ)⁻¹
  have ia : Integrable A ν := (integrable_const (μ := ν) (1:ℝ)).mono' measurable_subtype_coe.aestronglyMeasurable
    (ae_of_all _ fun a => by change ‖(a:ℝ)‖≤1; exact (Real.norm_of_nonneg a.2.1.le).le.trans a.2.2)
  have ib : Integrable B ν := (sign_inverse ρ w hw).1
  have val (z : Pair) : Real.cosh (fieldDifference z)=(A z.1*B z.2+B z.1*A z.2)/2 := by
    simp only [fieldDifference,Real.cosh_eq,Real.exp_sub,Real.exp_log z.1.2.1,Real.exp_log z.2.2.1,
      neg_sub,A,B,div_eq_mul_inv]; ring
  have H : (fun z : Pair => Real.cosh (fieldDifference z))=fun z => (A z.1*B z.2 + B z.1*A z.2)/2 := funext val
  rw [H]
  refine ⟨((ia.mul_prod ib).add (ib.mul_prod ia)).div_const 2,?_⟩
  change (∫ z : Pair, (A z.1*B z.2+B z.1*A z.2)/2 ∂ν.prod ν)=_
  rw [integral_div,integral_add (ia.mul_prod ib) (ib.mul_prod ia),integral_prod_mul,integral_prod_mul]
  have a : (∫ z, A z ∂ν)=Real.exp (-(ρ:ℝ)*moment w 1) := sign_mean ρ w
  have b : (∫ z, B z ∂ν)=Real.exp ((ρ:ℝ)*(inverseMoment w-1)) := (sign_inverse ρ w hw).2
  rw [a,b,show ∀ x y : ℝ, (x*y+y*x)/2=x*y by intros; ring,←Real.exp_add]
  congr 1
  have ip : Integrable (fun p : Message => (p:ℝ)) (w : Measure Message) := by simpa using integrable_monomial w 1
  have q (p : Message) : (p:ℝ)^2/(1-(p:ℝ)) = (1-(p:ℝ))⁻¹-1-(p:ℝ) := by field_simp [(sub_pos.mpr p.2.2).ne']; ring
  simp_rw [q]
  rw [integral_sub (f := fun p : Message => (1-(p:ℝ))⁻¹-1) (g := fun p : Message => (p:ℝ)) (hw.sub (integrable_const (1:ℝ))) ip,integral_sub (f := fun p : Message => (1-(p:ℝ))⁻¹) (g := fun _ : Message => (1:ℝ)) hw (integrable_const (1:ℝ)),integral_const,
    measureReal_univ_eq_one,one_smul]
  simp [moment,inverseMoment]; ring

theorem exp_abs_half_le (x : ℝ) : Real.exp (|x|/2) ≤ 2*Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith only [Real.exp_le_exp.mpr (show x/2 ≤ x by linarith only [hx]),Real.exp_nonneg (-x)]
  · rw [abs_of_nonpos hx]
    linarith only [Real.exp_le_exp.mpr (show -x/2 ≤ -x by linarith only [hx]),Real.exp_nonneg x]

end SurveyPropagation.Fourier
