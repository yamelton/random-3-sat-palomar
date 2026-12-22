module
public import MeasurePort
public import Unified.QuotientFirstZero
import all Unified.QuotientFirstZero
public import Direct.General
import all Direct.General
public import Criterion.Variational
import all Criterion.Variational
@[expose] public section


/-! Transport between probability measures on [0,1) and the literal
laws on [0,1] with no mass at one and a finite logarithmic moment. -/
open Filter MeasureTheory Set
open scoped unitInterval Topology
noncomputable section

namespace Random3SAT.Joint
open Unified.Quotient

def embed (x : Message) : I := ⟨x, x.2.1, x.2.2.le⟩
def clip (x : I) : Message :=
  ⟨if (x:ℝ) < 1 then (x:ℝ) else 0, by
    split
    · exact ⟨x.2.1,by assumption⟩
    · simp⟩

@[fun_prop] theorem embed_meas : Measurable embed := measurable_subtype_coe.subtype_mk

@[fun_prop] theorem clip_meas : Measurable clip :=
  (measurable_subtype_coe.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const).subtype_mk

@[simp] theorem clip_embed (x : Message) : clip (embed x) = x :=
  Subtype.ext (if_pos x.2.2)

theorem embed_clip {x : I} (hx : (x:ℝ) < 1) : embed (clip x) = x :=
  Subtype.ext (if_pos hx)

def law (y : Literal) : Survey :=
  ⟨y.val.map clip, Measure.isProbabilityMeasure_map clip_meas.aemeasurable⟩

theorem law_map (y : Literal) : (law y : Measure Message).map embed = y.val := by
  change (y.val.map clip).map embed = _
  rw [Measure.map_map embed_meas clip_meas]
  exact (Measure.map_congr (show embed ∘ clip =ᵐ[y.val] id from
    y.property.2.1.mono fun _ hx => embed_clip hx)).trans Measure.map_id

theorem embed_preserves (y : Literal) :
    MeasurePreserving embed (law y : Measure Message) y.val :=
  ⟨embed_meas,law_map y⟩

theorem embed_pi (y : Literal) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → Message => fun i => embed (x i))
      (Measure.pi (fun _ : Fin n => (law y : Measure Message))) (iid n y) :=
  measurePreserving_pi (fun _ : Fin n => (law y : Measure Message)) (fun _ => y.val)
    (f:=fun _ => embed) (fun _ => embed_preserves y)

theorem raw_eq (y : Literal) (n : ℕ) :
    raw n y = (Measure.pi (fun _ : Fin n => (law y : Measure Message))).map
      (product ∘ fun x i => embed (x i)) := by
  rw [raw,← (embed_pi y n).map_eq,Measure.map_map (product_cont n).measurable
    (embed_pi y n).measurable]

theorem log_meas : Measurable L :=
  ((measurable_const.sub measurable_subtype_coe).log).neg

theorem finite_clause (y : Literal) :
    Integrable clauseLog (Direct.triples (law y)) := by
  have hi := (raw_admissible (by decide : 0 < 3) y).2
  rw [raw_eq,integrable_map_measure log_meas.aestronglyMeasurable
    ((product_cont 3).measurable.comp (embed_pi y 3).measurable).aemeasurable] at hi
  exact integrable_neg_iff.mp (show Integrable (-clauseLog) (Direct.triples (law y)) from hi)

theorem clause_eq (y : Literal) :
    C 2 (moments y.val) = clauseCost (law y) := by
  rw [clause_cost,raw_eq,integral_map
    ((product_cont 3).measurable.comp (embed_pi y 3).measurable).aemeasurable
    log_meas.aestronglyMeasurable,clauseCost,← integral_neg]
  rfl

theorem first_eq (y : Literal) :
    moments y.val 0 = ∫ x, (x:ℝ) ∂(law y : Measure Message) := by
  simp only [moments,zero_add,pow_one]
  rw [← law_map y,integral_map embed_meas.aemeasurable
    continuous_subtype_val.aestronglyMeasurable]
  rfl

theorem admissible (y : Literal) (hy : moments y.val ≠ 0) : Admissible (law y) := by
  refine ⟨?_,finite_clause y⟩
  rw [← first_eq]
  have h := moments_regular y.property.2.1 y.property.2.2
  refine lt_of_le_of_ne (h.nn 0) ?_
  intro he
  have hi : Integrable (fun x : I => (x:ℝ)) y.val :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, (x:ℝ) ∂y.val) = 0 := by simpa [moments] using he.symm
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => x.2.1) hi).mp hz
  apply hy
  funext n
  exact (integral_congr_ae (ha.mono fun x hx =>
    show (x:ℝ)^(n+1) = (0:ℝ) by simp [hx])).trans (integral_zero _ _)

theorem literal_of_inverse (ν : Survey)
    (hi : Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message)) :
    ∃ y : Literal, law y = ν := by
  have he : ∀ᵐ x : I ∂(ν : Measure Message).map embed, (x:ℝ) < 1 := by
    rw [ae_map_iff embed_meas.aemeasurable (measurableSet_lt measurable_subtype_coe measurable_const)]
    exact ae_of_all _ fun x => x.2.2
  have hf : Integrable L ((ν : Measure Message).map embed) := by
    rw [integrable_map_measure log_meas.aestronglyMeasurable embed_meas.aemeasurable]
    apply hi.mono' (log_meas.comp embed_meas).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖-Real.log (1-(x:ℝ))‖ ≤ _
    rw [norm_neg]
    exact Direct.abs_log_le (sub_pos.mpr x.2.2) le_rfl (sub_le_self _ x.2.1)
  refine ⟨⟨_,Measure.isProbabilityMeasure_map embed_meas.aemeasurable,he,hf⟩,?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν : Measure Message).map embed).map clip = _
  rw [Measure.map_map clip_meas embed_meas,show clip ∘ embed = id from funext clip_embed,
    Measure.map_id]

end Random3SAT.Joint

