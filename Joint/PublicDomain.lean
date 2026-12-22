module
public import MeasurePort
public import Joint.Match
import all Joint.Match
@[expose] public section


/-! Independent domain checks for Theorem 1.1 at k = 3. The possible
nonzero intensity measures are exactly positive finite rates times
probability laws on the open interval with finite logarithmic moment. -/
open Filter MeasureTheory Set
open scoped unitInterval Topology ENNReal
noncomputable section

namespace Random3SAT.Joint.PublicAudit
open Unified Unified.Quotient Unified.ConcreteSite
open Stationarity Stationarity.Signs

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

abbrev OpenUnit := Set.Ioo (0:ℝ) 1

def includeMark (p : OpenUnit) : I := ⟨p,p.2.1.le,p.2.2.le⟩

def takeMark (p : I) : OpenUnit :=
  ⟨if (p:ℝ) ∈ Set.Ioo (0:ℝ) 1 then (p:ℝ) else 1/2, by split <;> first | assumption | norm_num⟩

@[fun_prop] theorem includeMark_meas : Measurable includeMark :=
  measurable_subtype_coe.subtype_mk

@[fun_prop] theorem takeMark_meas : Measurable takeMark :=
  (measurable_subtype_coe.ite
    (measurable_subtype_coe measurableSet_Ioo) measurable_const).subtype_mk

theorem include_takeMark {p : I} (h : (p:ℝ) ∈ Set.Ioo (0:ℝ) 1) :
    includeMark (takeMark p) = p := Subtype.ext (if_pos h)

def MarkDomain : Set (Measure I) :=
  {ω | ∃ c : ℝ, 0 < c ∧ ∃ ν : ProbabilityMeasure OpenUnit,
    Integrable (fun p : OpenUnit => -Real.log (1-(p:ℝ))) (ν : Measure OpenUnit) ∧
    ω = ENNReal.ofReal c • (ν : Measure OpenUnit).map includeMark}

theorem domain :
    MarkDomain = {ω | ∃ w : Intensity, w.val ≠ 0 ∧ ω = w.val} := by
  ext ω
  constructor
  · rintro ⟨c,hc,ν,hν,rfl⟩
    let m := (ν : Measure OpenUnit).map includeMark
    letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map includeMark_meas.aemeasurable
    have hm : Integrable L m :=
      (integrable_map_measure log_meas.aestronglyMeasurable includeMark_meas.aemeasurable).mpr hν
    have hp : ∀ᵐ p : I ∂m, 0 < (p:ℝ) := by
      rw [show m = (ν : Measure OpenUnit).map includeMark from rfl,
        ae_map_iff includeMark_meas.aemeasurable (measurableSet_lt measurable_const measurable_subtype_coe)]
      exact ae_of_all _ fun p => p.2.1
    have hu : ∀ᵐ p : I ∂m, (p:ℝ) < 1 := by
      rw [show m = (ν : Measure OpenUnit).map includeMark from rfl,
        ae_map_iff includeMark_meas.aemeasurable (measurableSet_lt measurable_subtype_coe measurable_const)]
      exact ae_of_all _ fun p => p.2.2
    have hs : IsFiniteMeasure (ENNReal.ofReal c • m) :=
      ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
    let w : Intensity := ⟨ENNReal.ofReal c • m,hs,Measure.ae_smul_measure hp _,
      Measure.ae_smul_measure hu _,hm.smul_measure ENNReal.ofReal_ne_top⟩
    refine ⟨w,Measure.measure_univ_ne_zero.mp ?_,rfl⟩
    change (ENNReal.ofReal c • m) univ ≠ 0
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact (ENNReal.ofReal_pos.mpr hc).ne'
  rintro ⟨w,hw,rfl⟩
  let c := (w.val univ).toReal
  have hc : ENNReal.ofReal c = w.val univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hc' : 0 < c := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hw) (measure_ne_top _ _)
  haveI := marks_prob hw
  let ν : ProbabilityMeasure OpenUnit :=
    ⟨(markLaw w).map takeMark,Measure.isProbabilityMeasure_map takeMark_meas.aemeasurable⟩
  have he : (ν : Measure OpenUnit).map includeMark = markLaw w := by
    change ((markLaw w).map takeMark).map includeMark = _
    rw [Measure.map_map includeMark_meas takeMark_meas]
    exact (Measure.map_congr (show includeMark ∘ takeMark =ᵐ[markLaw w] id from
      (marks_support w).mono fun _ h => include_takeMark h)).trans Measure.map_id
  have hl : Integrable L (markLaw w) :=
    w.property.2.2.2.smul_measure (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr hw))
  refine ⟨c,hc',ν,?_,?_⟩
  · rw [← he] at hl
    exact (integrable_map_measure log_meas.aestronglyMeasurable includeMark_meas.aemeasurable).mp hl
  · rw [hc,he,recover_marks hw]

theorem site_positive {w : Intensity} (hw : w.val ≠ 0) :
    ∀ᵐ p ∂(listLaw w).prod (listLaw w),
      0 < (p.1:ℝ) + p.2 - (p.1:ℝ)*p.2 := by
  have hs := (background w).safe
  rw [independent_lists hw] at hs
  refine (ae_of_ae_map flipPair_meas.aemeasurable hs).mono fun p hp => ?_
  rw [←pair_formula]
  exact (Background.limits (flipPair p) hp).1

#print axioms domain
#print axioms site_positive
end Random3SAT.Joint.PublicAudit
