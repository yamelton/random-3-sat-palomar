module
public import Stationarity.MomentTail
import all Stationarity.MomentTail
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section


/-!
# Calibration and conditional expectation

One may output a bit of success probability given by the first coordinate
(the prior) or by the second (the posterior). When all calibration moments
agree, these give exactly the same joint law of prior and bit. Taking the
mass of success over a prior event identifies the conditional expectation.
-/
open MeasureTheory Set
namespace Stationarity
noncomputable section

/-- The prior coordinate as a continuous map. -/
def priorCoord : C(Square, UnitI) := ⟨Prod.fst, continuous_fst⟩
/-- The reported probability as a continuous map. -/
def reportCoord : C(Square, UnitI) := ⟨Prod.snd, continuous_snd⟩

def putBit (b : UnitI) (p : Square) : Square := (p.1, b)

private theorem measurable_putBit (b : UnitI) : Measurable (putBit b) :=
  measurable_fst.prodMk measurable_const

/-- Keep the prior coordinate and output either zero or one, with conditional
probability of one equal to `f`. -/
def bitReport (μ : Measure Square) (f : C(Square, UnitI)) : Measure Square :=
  (μ.withDensity (fun p => ENNReal.ofReal (f p : ℝ))).map (putBit 1) +
  (μ.withDensity (fun p => ENNReal.ofReal (1 - (f p : ℝ)))).map (putBit 0)

theorem prior_bitReport (μ : Measure Square) (f : C(Square, UnitI)) :
    (bitReport μ f).map Prod.fst = μ.map Prod.fst := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
    bitReport, Measure.add_apply,
    Measure.map_apply (measurable_putBit 1) (hs.preimage measurable_fst),
    Measure.map_apply (measurable_putBit 0) (hs.preimage measurable_fst)]
  change (μ.withDensity _ (Prod.fst ⁻¹' s)) + (μ.withDensity _ (Prod.fst ⁻¹' s)) = _
  have hf : Continuous (fun p => (f p : ℝ)) := continuous_subtype_val.comp f.continuous
  rw [withDensity_apply _ (hs.preimage measurable_fst),
      withDensity_apply _ (hs.preimage measurable_fst),
      ← lintegral_add_left hf.measurable.ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_add (f _).property.1 (sub_nonneg.mpr (f _).property.2)]
  simp

instance bitReport_prob (μ : Measure Square) [IsProbabilityMeasure μ] (f : C(Square, UnitI)) :
    IsProbabilityMeasure (bitReport μ f) := by
  constructor
  have he := congrArg (fun m : Measure UnitI => m univ) (prior_bitReport μ f)
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    measure_univ] using he

theorem integral_bitReport (μ : Measure Square) [IsProbabilityMeasure μ] (f : C(Square, UnitI))
    (g : Square → ℝ) (hg : Continuous g) :
    (∫ p, g p ∂bitReport μ f) =
    (∫ p, (f p : ℝ) * g (p.1,1) ∂μ) +
    (∫ p, (1 - (f p : ℝ)) * g (p.1,0) ∂μ) := by
  have hf : Continuous (fun p => (f p : ℝ)) := continuous_subtype_val.comp f.continuous
  have hfc : Continuous (fun p => 1 - (f p : ℝ)) := continuous_const.sub hf
  letI : IsFiniteMeasure (μ.withDensity (fun p => ENNReal.ofReal (f p : ℝ))) :=
    isFiniteMeasure_withDensity
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).lintegral_lt_top.ne
  letI : IsFiniteMeasure (μ.withDensity (fun p => ENNReal.ofReal (1 - (f p : ℝ)))) :=
    isFiniteMeasure_withDensity
      (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).lintegral_lt_top.ne
  have hi {m : Measure Square} [IsFiniteMeasure m] : Integrable g m :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [bitReport, integral_add_measure hi hi,
      integral_map (measurable_putBit 1).aemeasurable hg.aestronglyMeasurable,
      integral_map (measurable_putBit 0).aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hfc.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [putBit, smul_eq_mul, ENNReal.toReal_ofReal (f _).property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (f _).property.2)]

theorem positive_moment_bitReport (μ : Measure Square) [IsProbabilityMeasure μ]
    (f : C(Square, UnitI)) (n l : ℕ) :
    mixedMoment (bitReport μ f) (n+1) l = ∫ p, (f p : ℝ) * (p.1 : ℝ)^l ∂μ := by
  rw [mixedMoment, integral_bitReport μ f (fun p => (p.2 : ℝ)^(n+1)*(p.1 : ℝ)^l)
    (((continuous_subtype_val.comp continuous_snd).pow (n+1)).mul
      ((continuous_subtype_val.comp continuous_fst).pow l))]
  simp

theorem zero_moment_bitReport (μ : Measure Square) (f : C(Square, UnitI)) (l : ℕ) :
    mixedMoment (bitReport μ f) 0 l = mixedMoment μ 0 l := by
  let g := fun x : UnitI => (x : ℝ)^l
  have hg : Continuous g := continuous_subtype_val.pow l
  have he := congrArg (fun m => ∫ x, g x ∂m) (prior_bitReport μ f)
  simp only [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable] at he
  simpa only [mixedMoment, pow_zero, one_mul, g] using he

theorem bitReport_calibrated (μ : Measure Square) [IsProbabilityMeasure μ] :
    Calibrated (bitReport μ priorCoord) := by
  intro l
  rw [positive_moment_bitReport μ priorCoord 0, zero_moment_bitReport]
  simp only [priorCoord, ContinuousMap.coe_mk, mixedMoment, pow_zero, one_mul, pow_succ']

theorem bitReport_prior_eq_report {μ : Measure Square} [IsProbabilityMeasure μ]
    (h : Calibrated μ) : bitReport μ priorCoord = bitReport μ reportCoord := by
  apply eq_of_all_mixedMoment
  intro n l
  cases n with
  | zero => rw [zero_moment_bitReport, zero_moment_bitReport]
  | succ n =>
    rw [positive_moment_bitReport, positive_moment_bitReport]
    simpa only [mixedMoment, pow_zero, pow_one, pow_succ', mul_one, one_mul,
      priorCoord, reportCoord, ContinuousMap.coe_mk] using (h l).symm

/-- The probability of a reported one above a Borel prior event. -/
theorem bitReport_success (μ : Measure Square) (f : C(Square, UnitI))
    {s : Set UnitI} (hs : MeasurableSet s) :
    (bitReport μ f).real ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' {1})) =
      ∫ p in Prod.fst ⁻¹' s, (f p : ℝ) ∂μ := by
  have he : MeasurableSet ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' ({1} : Set UnitI))) :=
    (hs.preimage measurable_fst).inter ((measurableSet_singleton _).preimage measurable_snd)
  have hc : Continuous (fun p => (f p : ℝ)) := continuous_subtype_val.comp f.continuous
  rw [Measure.real, bitReport, Measure.add_apply,
      Measure.map_apply (measurable_putBit 1) he, Measure.map_apply (measurable_putBit 0) he,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => (f p).property.1)
        hc.aestronglyMeasurable]
  have h1 : putBit 1 ⁻¹' ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' {1})) = Prod.fst ⁻¹' s := by
    ext x; simp [putBit]
  have h0 : putBit 0 ⁻¹' ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' {1})) = ∅ := by
    ext x; simp [putBit]
  rw [h1, h0, measure_empty, add_zero, withDensity_apply _ (hs.preimage measurable_fst)]

/-- Information generated by the prior only. -/
def priorInfo : MeasurableSpace Square :=
  MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace UnitI)

theorem priorInfo_le : priorInfo ≤ (inferInstance : MeasurableSpace Square) :=
  measurable_fst.comap_le

theorem calibrated_condExp {μ : Measure Square} [IsProbabilityMeasure μ] (hc : Calibrated μ) :
    μ[(fun p : Square => (p.2 : ℝ)) | priorInfo] =ᵐ[μ] (fun p => (p.1 : ℝ)) := by
  have hi : Integrable (fun p : Square => (p.1 : ℝ)) μ :=
    (continuous_subtype_val.comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : Square => (p.2 : ℝ)) μ :=
    (continuous_subtype_val.comp continuous_snd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq priorInfo_le hj
    (fun s _ _ => hi.integrableOn)
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have he := bitReport_success μ priorCoord ht
    rw [bitReport_prior_eq_report hc, bitReport_success μ reportCoord ht] at he
    exact he.symm
  · have hm : Measurable[priorInfo] (Prod.fst : Square → UnitI) := comap_measurable _
    exact (measurable_subtype_coe.comp hm).stronglyMeasurable.aestronglyMeasurable

theorem calibrated_of_condExp {μ : Measure Square} [IsProbabilityMeasure μ]
    (hc : μ[(fun p : Square => (p.2 : ℝ)) | priorInfo] =ᵐ[μ] (fun p => (p.1 : ℝ))) :
    Calibrated μ := by
  apply calibrated_of_integral
  intro f
  let X := fun p : Square => (p.2 : ℝ)
  let g := fun p : Square => f p.1
  have hm : Measurable[priorInfo] (Prod.fst : Square → UnitI) := comap_measurable _
  have hg : StronglyMeasurable[priorInfo] g := (f.continuous.measurable.comp hm).stronglyMeasurable
  have hx : Continuous X := continuous_subtype_val.comp continuous_snd
  have hfg : Continuous (X * g) := hx.mul (f.continuous.comp continuous_fst)
  have h1 : Integrable (X * g) μ := hfg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable X μ := hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ p, (X * g) p ∂μ) = _
  rw [← integral_condExp priorInfo_le]
  exact integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_right hg.aestronglyMeasurable h1 h2).trans
    (hc.mul (Filter.EventuallyEq.rfl : g =ᵐ[μ] g)))

theorem calibrated_iff_condExp (μ : Measure Square) [IsProbabilityMeasure μ] :
    Calibrated μ ↔ μ[(fun p : Square => (p.2 : ℝ)) | priorInfo] =ᵐ[μ] (fun p => (p.1 : ℝ)) :=
  ⟨calibrated_condExp, calibrated_of_condExp⟩

end
end Stationarity
