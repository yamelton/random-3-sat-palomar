module
public import SPAnalysis.ResponseMoments
import all SPAnalysis.ResponseMoments
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology Interval BigOperators

namespace SurveyPropagation.Response

private def single (r : ℕ) (b : Bool) (z : Pair × Message) : ℝ :=
  rootTest r (addMark b z.1 z.2)

private theorem ins_meas (b : Bool) : Measurable (fun z : Pair × Message => addMark b z.1 z.2) := by
  cases b <;> simp only [addMark,Bool.false_eq_true,if_false,if_true] <;> unfold SurveyPropagation.insert <;> fun_prop

private theorem test_meas (r : ℕ) : Measurable (rootTest r) :=
  (measurable_subtype_coe.comp measurable_root).pow_const _

private theorem single_int (r : ℕ) (b : Bool) (μ : Measure (Pair × Message)) [IsFiniteMeasure μ] :
    Integrable (single r b) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' ((test_meas r).comp (ins_meas b)).aestronglyMeasurable
  apply ae_of_all
  intro z
  let ab := addMark b z.1 z.2
  let q := root ab.1 ab.2
  change ‖(q:ℝ)^r‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg q.2.1 _)]; exact pow_le_one₀ q.2.1 q.2.2.le

private theorem eval_single (ρ : ℝ≥0) (w v : Law) (b : Bool) (r : ℕ) :
    mean (markedLaw ρ w v b) (rootTest r) =
      ∫ z, single r b z ∂(pairLaw ρ w : Measure Pair).prod (v : Measure Message) := by
  unfold mean markedLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map (ins_meas b).aemeasurable (test_meas r).aestronglyMeasurable]
  rfl

private theorem rhs_int (r : ℕ) (μ : Measure (Pair × Message)) [IsFiniteMeasure μ] :
    Integrable (fun z : Pair × Message => rhs r z.1 z.2) μ :=
  (single_int r false μ).add (single_int r true μ)

private theorem two_marks (ρ : ℝ≥0) (w v : Law) (r : ℕ) :
    mean (markedLaw ρ w v true) (rootTest r)+mean (markedLaw ρ w v false) (rootTest r) =
      ∫ z, ∫ p, rhs r z p ∂(v : Measure Message) ∂(pairLaw ρ w : Measure Pair) := by
  let μ := (pairLaw ρ w : Measure Pair).prod (v : Measure Message)
  rw [eval_single,eval_single,add_comm,←integral_add (single_int r false μ) (single_int r true μ)]
  exact integral_prod (fun z : Pair × Message => rhs r z.1 z.2) (rhs_int r μ)

theorem gap_integral (ρ : ℝ≥0) (u v w : Law) (r : ℕ) :
    insertionChange ρ w u v (rootTest r) =
      ∫ z, ((∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))) ∂(pairLaw ρ w : Measure Pair) := by
  rw [insertionChange,two_marks,two_marks,integral_sub
    (rhs_int r ((pairLaw ρ w : Measure Pair).prod (v : Measure Message))).integral_prod_left
    (rhs_int r ((pairLaw ρ w : Measure Pair).prod (u : Measure Message))).integral_prod_left]

/-- Integrate any affine pointwise majorant for both oriented insertions.
Only the mean of the first sign factor is needed. -/
theorem lift_response_bound (ρ : ℝ≥0) (u v : Law) (r : ℕ) (a b Z : ℝ) (a0 : 0 ≤ a)
    (fixedField : ∀ z : Pair, |(∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))| ≤ a*(z.1:ℝ)+b)
    (hz : ∀ s : Icc (0:ℝ) 1, Real.exp (-(ρ:ℝ)*moment (mixedWarnings u v s) 1) ≤ Z) :
    |mean (pairLaw ρ v) (rootTest r)-mean (pairLaw ρ u) (rootTest r)| ≤ (ρ:ℝ)*(a*Z+b) := by
  have gain (w : Law) :
      |insertionChange ρ w u v (rootTest r)| ≤ a*Real.exp (-(ρ:ℝ)*moment w 1)+b := by
    let μ := (pairLaw ρ w : Measure Pair)
    have int : Integrable (fun z : Pair => (z.1:ℝ)) μ := by
      apply (integrable_const (μ := μ) (1:ℝ)).mono' (by fun_prop)
      exact ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg z.1.2.1.le]; exact z.1.2.2
    have val : (∫ z : Pair, (z.1:ℝ) ∂μ)=Real.exp (-(ρ:ℝ)*moment w 1) := by
      change (∫ z : Pair, (z.1:ℝ) ∂(signLaw ρ w : Measure Factor).prod (signLaw ρ w : Measure Factor))=_
      rw [integral_fun_fst (fun z : Factor => (z:ℝ)),measureReal_univ_eq_one,one_smul,sign_mean]
    rw [gap_integral,←Real.norm_eq_abs]
    have bd := norm_integral_le_of_norm_le (f := fun z : Pair => (∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message)))
      ((int.const_mul a).add (integrable_const (μ := μ) b)) (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using fixedField z)
    refine bd.trans_eq ?_
    change (∫ z, a*(z.1:ℝ)+b ∂μ)=_
    rw [integral_add (int.const_mul a) (integrable_const _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,val]
  rw [variation,←Real.norm_eq_abs]
  have bound := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) 1)
    (f := fun s => (ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (rootTest r))
    (C := (ρ:ℝ)*(a*Z+b)) measure_Ioc_lt_top (fun s _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (NNReal.coe_nonneg ρ)]
      apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg ρ)
      exact (gain _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hz (clip s)) a0) _))
  simpa using bound

theorem insertion_estimate (ρ : ℝ≥0) (u v w : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    (r : ℕ) :
    |insertionChange ρ w u v (rootTest r)| ≤
      (r:ℝ)*Real.exp (-(ρ:ℝ)*moment w 1)*|moment v 1-moment u 1|+2*tailGap u v := by
  let μ := (pairLaw ρ w : Measure Pair)
  let d := |moment v 1-moment u 1|
  have int : Integrable (fun z : Pair => (z.1:ℝ)) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg z.1.2.1.le]; exact z.1.2.2
  have val : (∫ z : Pair, (z.1:ℝ) ∂μ)=Real.exp (-(ρ:ℝ)*moment w 1) := by
    change (∫ z : Pair, (z.1:ℝ) ∂(signLaw ρ w : Measure Factor).prod (signLaw ρ w : Measure Factor))=_
    rw [integral_fun_fst (fun z : Factor => (z:ℝ)),measureReal_univ_eq_one,one_smul,sign_mean]
  rw [gap_integral,←Real.norm_eq_abs]
  have hb := ((int.const_mul (r:ℝ)).mul_const d).add (integrable_const (μ := μ) (2*tailGap u v))
  have bd := norm_integral_le_of_norm_le (f := fun z : Pair => (∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))) hb (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using fixed_field u v hu hv z r)
  refine bd.trans_eq ?_
  change (∫ z, (r:ℝ)*(z.1:ℝ)*d+2*tailGap u v ∂μ)=_
  rw [integral_add ((int.const_mul (r:ℝ)).mul_const d) (integrable_const _),integral_mul_const,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,val]

/-- Uniform bounds on the mean factor along a mixture give true output
moment bounds. The endpoints are the original, unmixed warning laws. -/
theorem output_estimate (ρ : ℝ≥0) (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    {Z : ℝ} (hz : ∀ s : Icc (0:ℝ) 1, Real.exp (-(ρ:ℝ)*moment (mixedWarnings u v s) 1) ≤ Z) (r : ℕ) :
    |mean (pairLaw ρ v) (rootTest r)-mean (pairLaw ρ u) (rootTest r)| ≤
      (ρ:ℝ)*((r:ℝ)*Z*|moment v 1-moment u 1|+2*tailGap u v) := by
  rw [variation,←Real.norm_eq_abs]
  have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) 1)
    (f := fun s => (ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (rootTest r))
    (C := (ρ:ℝ)*((r:ℝ)*Z*|moment v 1-moment u 1|+2*tailGap u v)) measure_Ioc_lt_top (fun s _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (NNReal.coe_nonneg ρ)]
      apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg ρ)
      exact (insertion_estimate ρ u v _ hu hv r).trans (by gcongr; exact hz (clip s)))
  simpa using h

end SurveyPropagation.Response
