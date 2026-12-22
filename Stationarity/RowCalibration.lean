module
public import Stationarity.Row
import all Stationarity.Row
@[expose] public section


/-! The row experiment preserves calibration, including the arbitrary count mixture. -/

open Filter MeasureTheory Set
namespace Stationarity
noncomputable section

theorem flipLaw_calibrated {Q : Law} (hc : Calibrated (Q : Measure Square)) :
    Calibrated (flipLaw Q : Measure Square) := by
  apply calibrated_of_integral
  intro f
  have hx : Continuous (fun p : Square => (p.2:ℝ) * f p.1) := by fun_prop
  have hy : Continuous (fun p : Square => (p.1:ℝ) * f p.1) := by fun_prop
  rw [flipLaw, ProbabilityMeasure.toMeasure_map,
    integral_map flipPair_meas.aemeasurable hx.aestronglyMeasurable,
    integral_map flipPair_meas.aemeasurable hy.aestronglyMeasurable]
  have h₀ : Continuous flipPair := by unfold flipPair flipUnit; fun_prop
  apply sub_eq_zero.mp
  erw [← integral_sub ((hx.comp h₀).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hy.comp h₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let g (p : Square) := - f (flipUnit p.1)
  have hm : Measurable[priorInfo] (Prod.fst : Square → UnitI) := comap_measurable _
  have mg : StronglyMeasurable[priorInfo] g :=
    (f.continuous.measurable.comp (flipUnit_meas.comp hm)).neg.stronglyMeasurable
  have cg : Continuous g := by unfold g flipUnit; fun_prop
  have he := (affine_cancels hc mg (cg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).2
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) he
  change (1-(p.2:ℝ)) * f (flipUnit p.1) - (1-(p.1:ℝ))*f (flipUnit p.1) =
    ((p.2:ℝ)-p.1)*(-f (flipUnit p.1))
  ring


theorem fixedRow_calibrated {Q : Law} (hc : Calibrated (Q : Measure Square)) (d n : ℕ) :
    Calibrated (fixedRow d Q n : Measure Square) := by
  cases n with
  | zero =>
    intro l
    simp [mixedMoment, fixedRow]
  | succ n =>
    have h := flipLaw_calibrated (starClause_calibrated hc hc (d-1))
    exact flipLaw_calibrated (starClause_calibrated h h n)

theorem iidRow_moment (counts : ProbabilityMeasure ℕ) (Q : Law) (d n l : ℕ) :
    mixedMoment (iidRow counts d Q) n l =
    (∫⁻ k, ENNReal.ofReal (mixedMoment (fixedRow d Q k) n l) ∂(counts : Measure ℕ)).toReal := by
  let f := fun p : Square => (p.2:ℝ)^n * (p.1:ℝ)^l
  have hm : Continuous f := by unfold f; fun_prop
  have hn (m : Measure Square) : 0 ≤ᶠ[ae m] f :=
    Eventually.of_forall fun p => mul_nonneg (pow_nonneg p.2.property.1 _) (pow_nonneg p.1.property.1 _)
  have he (k : ℕ) : ENNReal.ofReal (mixedMoment (fixedRow d Q k) n l) =
      ∫⁻ p, ENNReal.ofReal (f p) ∂(fixedRow d Q k : Measure Square) :=
    ofReal_integral_eq_lintegral_ofReal
      (hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hn _)
  simp_rw [he]
  change (∫ p, f p ∂(iidRow counts d Q : Measure Square)) = _
  rw [integral_eq_lintegral_of_nonneg_ae (hn _) hm.aestronglyMeasurable]
  congr 1
  exact Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    hm.measurable.ennreal_ofReal.aemeasurable

theorem iidRow_calibrated {Q : Law} (hc : Calibrated (Q : Measure Square))
    (counts : ProbabilityMeasure ℕ) (d : ℕ) :
    Calibrated (iidRow counts d Q : Measure Square) := by
  intro l
  rw [iidRow_moment, iidRow_moment]
  simp_rw [fun k => fixedRow_calibrated hc d k l]

end
end Stationarity

