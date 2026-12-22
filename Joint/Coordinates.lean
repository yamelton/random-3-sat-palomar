module
public import Joint.Actual
import all Joint.Actual
@[expose] public section


/-! Equivalence with the paper's descriptions of a nonzero survey and
an intensity. A zero score can be stated as an equality of integrals.
Their integrability follows from the one logarithmic moment. -/
open Filter MeasureTheory Set
open scoped unitInterval Topology ENNReal
noncomputable section

namespace Random3SAT.Published
open Joint.PublicAudit
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem recover_input (x : Input) :
    (intensity x univ).toReal = x.rate ∧
    ((intensity x univ)⁻¹ • intensity x).map takeMark = (x.law : Measure Mark) := by
  rw [mass, ENNReal.toReal_ofReal x.positive.le]
  refine ⟨rfl,?_⟩
  change ((ENNReal.ofReal x.rate)⁻¹ •
     (ENNReal.ofReal x.rate • (x.law : Measure Mark).map includeMark)).map takeMark = _
  have hid : takeMark ∘ includeMark = id := by
    funext p
    exact Subtype.ext (if_pos p.2)
  rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr x.positive).ne'
    ENNReal.ofReal_ne_top, one_smul, Measure.map_map takeMark_meas includeMark_meas,
    hid, Measure.map_id]

theorem intensity_injective : Function.Injective intensity := by
  intro x y he
  have hc : x.rate = y.rate := by rw [← (recover_input x).1, he, (recover_input y).1]
  have hl : x.law = y.law := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [← (recover_input x).2, he, (recover_input y).2]
  cases x
  cases y
  cases hc
  cases hl
  rfl

theorem nonzero (ν : Survey) :
    (0 < ∫ p, (p:ℝ) ∂(ν : Measure Message)) ↔
      (ν : Measure Message) ≠ Measure.dirac ⟨0, le_rfl, zero_lt_one⟩ := by
  constructor
  · intro hm he
    rw [he, integral_dirac] at hm
    exact (lt_irrefl (0:ℝ)) hm
  intro hn
  have hi : Integrable (fun p : Message => (p:ℝ)) (ν : Measure Message) := by
    refine (integrable_const (1:ℝ)).mono' continuous_subtype_val.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]; exact x.2.2.le)
  have nn : (0:Message → ℝ) ≤ (fun p : Message => (p:ℝ)) := fun p => p.2.1
  refine lt_of_le_of_ne (integral_nonneg nn) ?_
  intro h
  have zero := (integral_eq_zero_iff_of_nonneg nn hi).mp h.symm
  have fixed : id =ᶠ[ae (ν : Measure Message)] (fun _ => (⟨0, le_rfl, zero_lt_one⟩ : Message)) :=
    zero.mono fun _ hx => Subtype.ext hx
  have he := Measure.map_congr (mβ := inferInstanceAs (MeasurableSpace Message)) fixed
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at he
  exact hn he

theorem zero_law_iff (r : ℝ) (ν : Survey) :
    ZeroLaw r ν ↔
      Integrable (fun p : Message => -Real.log (1-(p:ℝ))) (ν : Measure Message) ∧
      (ν : Measure Message) ≠ Measure.dirac ⟨0, le_rfl, zero_lt_one⟩ ∧
      (sides r ν).map output = (ν : Measure Message) ∧
      (∫ p, siteLog p ∂sides r ν) =
        2*r*(∫ x, clauseLog x ∂(Measure.pi (fun _ : Fin 3 => (ν : Measure Message)))) := by
  rw [← nonzero]
  constructor
  · rintro ⟨hl,hm,hf,hz⟩
    exact ⟨hl,hm,hf,hz.2.2⟩
  rintro ⟨hl,hm,hf,hz⟩
  obtain ⟨y,rfl⟩ := (survey_domain ν).mp hl
  have hi := Joint.finite_clause y
  exact ⟨hl,hm,hf,(site_of_clause hi r).1,hi,hz⟩

theorem iterates_unique {r : ℝ} {μ ν : ℕ → Survey}
    (h : Iterates r μ) (k : Iterates r ν) : μ = ν := by
  funext n
  induction n with
  | zero => exact ProbabilityMeasure.toMeasure_injective (h.1.trans k.1.symm)
  | succ n ih =>
    apply ProbabilityMeasure.toMeasure_injective
    rw [h.2 n,k.2 n,ih]

theorem limit_unique {r : ℝ} {μ ν : ℕ → Survey} {a b : Survey}
    (h : Iterates r μ) (k : Iterates r ν)
    (ha : Tendsto μ atTop (𝓝 a)) (hb : Tendsto ν atTop (𝓝 b)) : a = b := by
  rw [iterates_unique h k] at ha
  exact tendsto_nhds_unique ha hb

/-- The selected iteration specifies a single input. No uniqueness for
arbitrary minimizers is asserted. -/
theorem selected_input_unique (h : Proposition_7_4) :
    ∃! x : Input, ∃ (μ : ℕ → Survey) (ν : Survey),
      Iterates alpha μ ∧ Tendsto μ atTop (𝓝 ν) ∧ ZeroLaw alpha ν ∧
        intensity x = requests alpha ν ∧ R x = alpha := by
  obtain ⟨μ,ν,x,hi,hc,hz,hx,he⟩ := selected_witness h
  refine ⟨x,⟨μ,ν,hi,hc,hz,hx,he⟩,?_⟩
  rintro y ⟨μ',ν',hi',hc',_,hy,_⟩
  apply intensity_injective
  rw [hy,limit_unique hi' hi hc' hc,hx]

end Random3SAT.Published
