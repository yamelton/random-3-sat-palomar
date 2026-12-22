module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import SPAnalysis.FieldAttenuation
import all SPAnalysis.FieldAttenuation
public import SPAnalysis.GramLaws
import all SPAnalysis.GramLaws
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal

namespace SurveyPropagation.Fourier

private theorem poisson_first (ρ : ℝ≥0) : HasSum (fun n : ℕ => poissonPMFReal ρ n*(n:ℝ)) (ρ:ℝ) := by
  have step (n : ℕ) : poissonPMFReal ρ (n+1)*((n+1:ℕ):ℝ)=(ρ:ℝ)*poissonPMFReal ρ n := by
    simp only [poissonPMFReal,Nat.factorial_succ,Nat.cast_mul,pow_succ]; field_simp
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero,step]
  simpa only [mul_one] using (poissonPMFRealSum ρ).mul_left (ρ:ℝ)

theorem log_factor_int (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    Integrable (fun a : Factor => -Real.log (a:ℝ)) (signLaw ρ w : Measure Factor) ∧
    Integrable (fun a : Factor => (Real.log (a:ℝ))^2) (signLaw ρ w : Measure Factor) := by
  have base := (sign_inverse ρ w hw).1
  refine ⟨base.mono' (show Measurable (fun a : Factor => -Real.log (a:ℝ)) by fun_prop).aestronglyMeasurable (ae_of_all _ fun a => ?_),
    (base.const_mul 2).mono' (show Measurable (fun a : Factor => (Real.log (a:ℝ))^2) by fun_prop).aestronglyMeasurable (ae_of_all _ fun a => ?_)⟩
  · have h := Real.add_one_le_exp (-Real.log (a:ℝ))
    have pos := neg_nonneg.mpr (Real.log_nonpos a.2.1.le a.2.2)
    rw [Real.exp_neg,Real.exp_log a.2.1] at h
    rw [Real.norm_of_nonneg pos]; linarith only [h]
  · have h := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr (Real.log_nonpos a.2.1.le a.2.2))
    rw [Real.exp_neg,Real.exp_log a.2.1] at h
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith only [h,Real.log_nonpos a.2.1.le a.2.2]

theorem sign_log_mean (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    (∫ a : Factor, -Real.log (a:ℝ) ∂(signLaw ρ w : Measure Factor))=(ρ:ℝ)*∫ p, logCost p ∂(w : Measure Message) := by
  let F (a : Factor) := -Real.log (a:ℝ)
  have fm : Measurable F := by unfold F; fun_prop
  have ci : Integrable logCost (w : Measure Message) := hw.mono' (show Measurable logCost by unfold logCost; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_of_nonneg (logCost_nonneg p)).le.trans (logCost_le_inverse p))
  have expected (n : ℕ) : (∫ a, F a ∂(conditionalSign w n : Measure Factor))=(n:ℝ)*∫ p, logCost p ∂(w : Measure Message) := by
    change (∫ a, F a ∂Measure.map signProduct (iid n w : Measure (Fin n → Message)))=_
    rw [integral_map (measurable_signProduct n).aemeasurable fm.aestronglyMeasurable]
    have sv (a : Fin n → Message) : F (signProduct a)=∑ i, logCost (a i) := by
      change -Real.log (∏ i, (1-(a i:ℝ)))=_
      rw [Real.log_prod _ _ (fun i _ => (sub_pos.mpr (a i).2.2).ne'),←Finset.sum_neg_distrib]; rfl
    simp_rw [sv]
    change (∫ a : Fin n → Message, ∑ i, logCost (a i) ∂Measure.pi (fun _ => (w : Measure Message)))=_
    rw [integral_finset_sum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => (w : Measure Message)) (i := i) ci]
    simp_rw [integral_comp_eval (μ := fun _ : Fin n => (w : Measure Message)) ci.aestronglyMeasurable]
    simp
  have hi : Integrable F (signLaw ρ w : Measure Factor) := (log_factor_int ρ w hw).1
  change (∫ a, F a ∂(signLaw ρ w : Measure Factor))=_
  rw [signLaw_sum] at hi ⊢
  rw [integral_sum_measure hi,←(poisson_first ρ).tsum_eq,←tsum_mul_right]
  apply tsum_congr
  intro n
  rw [integral_smul_measure,ENNReal.toReal_ofReal poissonPMFReal_nonneg,expected,smul_eq_mul]
  ring

theorem field_square_int (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    Integrable (fun z : Pair => (fieldDifference z)^2) (Response.pairLaw ρ w : Measure Pair) := by
  let ν := (signLaw ρ w : Measure Factor)
  have h := (log_factor_int ρ w hw).2
  apply (((h.comp_fst ν).add (h.comp_snd ν)).const_mul 2).mono' (show Measurable (fun z : Pair => (fieldDifference z)^2) by unfold fieldDifference; fun_prop).aestronglyMeasurable
  apply ae_of_all
  intro z; rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (Real.log (z.1:ℝ)-Real.log (z.2:ℝ))^2 ≤ 2*((Real.log (z.1:ℝ))^2+(Real.log (z.2:ℝ))^2)
  nlinarith only [sq_nonneg (Real.log (z.1:ℝ)+Real.log (z.2:ℝ))]

end SurveyPropagation.Fourier
