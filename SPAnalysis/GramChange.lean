module
public import SPAnalysis.MomentGram
import all SPAnalysis.MomentGram
public import SPAnalysis.FieldResponse
import all SPAnalysis.FieldResponse
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

private theorem joint_int (μ : Measure (Pair × Message)) [IsFiniteMeasure μ] (r : ℕ) :
    Integrable (fun z : Pair × Message => rootDelta r z.2 z.1) μ :=
  (integrable_const (μ := μ) (2:ℝ)).mono' (rootDelta_meas r).aestronglyMeasurable
    (ae_of_all _ fun z => rootDelta_bound r z.2 z.1)

private theorem change_as_rows (ρ : ℝ≥0) (w u v : Law) (r : ℕ) :
    Response.insertionChange ρ w u v (Response.rootTest r) =
      (∫ p, rowValue ρ w r p ∂(v : Measure Message))-(∫ p, rowValue ρ w r p ∂(u : Measure Message)) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  have fixed (a : Law) (z : Pair) : Integrable (fun p => rootDelta r p z) (a : Measure Message) :=
    (integrable_const (μ := (a : Measure Message)) (2:ℝ)).mono'
      ((rootDelta_meas r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun p => rootDelta_bound r p z)
  have center (a : Law) (z : Pair) :
      (∫ p, Response.rhs r z p ∂(a : Measure Message))=
        (∫ p, rootDelta r p z ∂(a : Measure Message))+2*Response.rootTest r z := by
    have val (p : Message) : Response.rhs r z p=rootDelta r p z+2*Response.rootTest r z := by
      unfold Response.rhs rootDelta delta; ring
    simp_rw [val]
    rw [integral_add (fixed a z) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
  have inte (a : Law) : Integrable (Function.uncurry (fun (z : Pair) (p : Message) => rootDelta r p z)) (μ.prod (a : Measure Message)) :=
    joint_int _ r
  have row (a : Law) : (∫ z, ∫ p, rootDelta r p z ∂(a : Measure Message) ∂μ)=
      ∫ p, rowValue ρ w r p ∂(a : Measure Message) := integral_integral_swap (inte a)
  rw [Response.gap_integral]
  simp_rw [center,add_sub_add_right_eq_sub]
  have left (a : Law) : Integrable (fun z => ∫ p, rootDelta r p z ∂(a : Measure Message)) μ := (inte a).integral_prod_left
  change (∫ z, ((∫ p, rootDelta r p z ∂(v : Measure Message))-(∫ p, rootDelta r p z ∂(u : Measure Message))) ∂μ)=_
  rw [integral_sub (left v) (left u),row,row]

theorem integrate_row (ρ : ℝ≥0) (w a : Law) (ha : finiteInverse a) (r : ℕ) :
    HasSum (fun j => momentCoefficient ρ w r j*moment a (j+1))
      (∫ p, rowValue ρ w (r+1) p ∂(a : Measure Message)) := by
  let B := momentCoefficient ρ w r
  let f (j : ℕ) (p : Message) := B j*(p:ℝ)^(j+1)
  have hi (j : ℕ) : Integrable (f j) (a : Measure Message) := (integrable_monomial a _).const_mul _
  have val (j : ℕ) : (∫ p, f j p ∂(a : Measure Message))=B j*moment a (j+1) := by
    dsimp only [f]; rw [integral_const_mul]; rfl
  have nval (j : ℕ) : (∫ p, ‖f j p‖ ∂(a : Measure Message))=|B j| * moment a (j+1) := by
    have each (p : Message) : ‖f j p‖=|B j| * (p:ℝ)^(j+1) := by
      dsimp only [f]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg p.2.1 _)]
    simp_rw [each]; rw [integral_const_mul]; rfl
  have sn := (summable_nat_add_iff 1).mpr (hasSum_moments a ha).summable
  have sm : Summable (fun j => ∫ p, ‖f j p‖ ∂(a : Measure Message)) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (sn.mul_left (2*((r:ℝ)+1)))
    intro j; rw [nval]
    exact mul_le_mul_of_nonneg_right (moment_coefficient_bound ρ w r j) (moment_nonneg _ _)
  have result := hasSum_integral_of_summable_integral_norm hi sm
  have eqn (p : Message) : (∑' j, f j p)=rowValue ρ w (r+1) p := (row_expansion ρ w p r).tsum_eq
  simpa only [eqn,val] using result

/-- The Gram entries give the variation of the actual SP moment. No
differentiation of an infinite matrix or interchange of formal coefficients is used. -/
theorem gram_change (ρ : ℝ≥0) (w u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) (r : ℕ) :
    HasSum (fun j => momentCoefficient ρ w r j*(moment v (j+1)-moment u (j+1)))
      (Response.insertionChange ρ w u v (Response.rootTest (r+1))) := by
  rw [change_as_rows]
  apply ((integrate_row ρ w v hv r).sub (integrate_row ρ w u hu r)).congr_fun
  intro j; ring

end SurveyPropagation.Fourier
