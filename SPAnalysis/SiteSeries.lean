module
public import SPAnalysis.Score
import all SPAnalysis.Score
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal

namespace SurveyPropagation

/-- Complement of a sign factor, a message in the half-open interval. -/
def signComplement (a : Factor) : Message := ⟨1-(a:ℝ),sub_nonneg.mpr a.2.2,sub_lt_self _ a.2.1⟩

@[fun_prop] theorem measurable_signComplement : Measurable signComplement := by
  unfold signComplement; fun_prop

@[fun_prop] theorem measurable_scaled : Measurable (fun ab : Message × Message => scaled ab.1 ab.2) := by
  unfold scaled; fun_prop

/-- Moment expansion of the expected log cost of two independent messages,
allowing different input laws and an inverse-moment cap on the first. -/
theorem mixed_log_series (x y : Law) (hi : finiteInverse x) :
    HasSum (fun j : ℕ => moment x (j+1)*moment y (j+1)/(j+1:ℕ))
      (∫ ab : Message × Message, logCost (scaled ab.1 ab.2) ∂(x : Measure Message).prod y) := by
  let law : Law := (x.prod y).map measurable_scaled.aemeasurable
  have hmeas : Measurable (fun r : Message => (1-(r:ℝ))⁻¹) := by fun_prop
  have hcap : finiteInverse law := by
    change Integrable (fun r : Message => (1-(r:ℝ))⁻¹) (Measure.map (fun ab : Message × Message => scaled ab.1 ab.2) ((x : Measure Message).prod (y : Measure Message)))
    rw [integrable_map_measure hmeas.aestronglyMeasurable measurable_scaled.aemeasurable]
    apply (hi.comp_fst (y : Measure Message)).mono' (hmeas.comp measurable_scaled).aestronglyMeasurable
    apply ae_of_all
    intro ab
    change ‖(1-(scaled ab.1 ab.2:ℝ))⁻¹‖ ≤ (1-(ab.1:ℝ))⁻¹
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr (scaled ab.1 ab.2).2.2))]
    apply (inv_le_inv₀ (sub_pos.mpr (scaled ab.1 ab.2).2.2) (sub_pos.mpr ab.1.2.2)).mpr
    exact sub_le_sub_left (mul_le_of_le_one_right ab.1.2.1 ab.2.2.2.le) _
  have eqn (j : ℕ) : moment law j = moment x j * moment y j := by
    unfold moment
    change (∫ r : Message, (r:ℝ)^j ∂Measure.map (fun ab : Message × Message => scaled ab.1 ab.2) ((x : Measure Message).prod (y : Measure Message))) = _
    rw [integral_map measurable_scaled.aemeasurable (by fun_prop : AEStronglyMeasurable (fun r : Message => (r:ℝ)^j) _)]
    simp only [scaled,mul_pow]
    exact integral_prod_mul (fun a : Message => (a:ℝ)^j) (fun b : Message => (b:ℝ)^j)
  have h := hasSum_logCost law hcap
  simp_rw [eqn] at h
  have hm : Measurable logCost := by unfold logCost; fun_prop
  simpa only [law,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,integral_map measurable_scaled.aemeasurable hm.aestronglyMeasurable] using h

def complementLaw (rate : ℝ≥0) (w : Law) : Law :=
  (signLaw rate w).map measurable_signComplement.aemeasurable

theorem complement_inverse (rate : ℝ≥0) (w : Law) (hi : finiteInverse w) :
    finiteInverse (complementLaw rate w) ∧ inverseMoment (complementLaw rate w) = Real.exp ((rate:ℝ)*(inverseMoment w-1)) := by
  have hm : Measurable (fun r : Message => (1-(r:ℝ))⁻¹) := by fun_prop
  have h := sign_inverse rate w hi
  simpa only [finiteInverse,inverseMoment,complementLaw,ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hm.aestronglyMeasurable measurable_signComplement.aemeasurable,
    integral_map measurable_signComplement.aemeasurable hm.aestronglyMeasurable,
    Function.comp_def,signComplement,sub_sub_cancel] using h

/-- Nonnegative moment representation of the true expected site cost.
Each moment is taken under the actual one-sign Poisson law. -/
theorem site_series (rate : ℝ≥0) (w : Law) (hi : finiteInverse w) :
    HasSum (fun j : ℕ => (moment (complementLaw rate w) (j+1))^2/(j+1:ℕ))
      (∫ ab : Factor × Factor, siteCost ab.1 ab.2 ∂(signLaw rate w : Measure Factor).prod (signLaw rate w)) := by
  let x := complementLaw rate w
  have h := mixed_log_series x x (complement_inverse rate w hi).1
  have eqn (ab : Factor × Factor) : logCost (scaled (signComplement ab.1) (signComplement ab.2)) = siteCost ab.1 ab.2 := by
    unfold logCost scaled signComplement siteCost normalizer
    dsimp
    congr 2
    ring
  have hm : Measurable (fun ab : Message × Message => logCost (scaled ab.1 ab.2)) := by
    exact (show Measurable logCost by unfold logCost; fun_prop).comp measurable_scaled
  have full := measurable_signComplement.prodMap measurable_signComplement
  simp only [x,complementLaw,ProbabilityMeasure.toMeasure_map,Measure.map_prod_map _ _ measurable_signComplement measurable_signComplement,
    integral_map full.aemeasurable hm.aestronglyMeasurable,← sq] at h
  change HasSum _ (∫ ab : Factor × Factor, logCost (scaled (signComplement ab.1) (signComplement ab.2)) ∂(signLaw rate w : Measure Factor).prod (signLaw rate w)) at h
  simpa only [eqn] using h

end SurveyPropagation
