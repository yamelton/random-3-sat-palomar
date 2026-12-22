module
public import MeasurePort
public import Joint.PublicDomain
import all Joint.PublicDomain
@[expose] public section


/-! Independent checks of all three floor regimes and the selected-law
and arbitrary-law quantifiers. These lemmas use only the joint statement
as an explicit hypothesis. -/
open Filter MeasureTheory Set
open scoped unitInterval Topology ENNReal Classical
noncomputable section

namespace Random3SAT.Joint.PublicAudit
open Unified Unified.Quotient Unified.ConcreteSite

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem floor_models (h : Theorem_1_1) (α : ℝ) (ha : 0 ≤ α) :
    (α < alphaVar →
      Tendsto (fun n : ℕ => probability n ⌊α*n⌋₊) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => setProbability n ⌊α*n⌋₊) atTop (𝓝 1)) ∧
    (alphaVar < α →
      Tendsto (fun n : ℕ => probability n ⌊α*n⌋₊) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => setProbability n ⌊α*n⌋₊) atTop (𝓝 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
       Tendsto (fun n : ℕ => frequency (@violations n ⌊α*n⌋₊) (fun v => δ*n ≤ v)) atTop (𝓝 1) ∧
       Tendsto (fun n : ℕ => frequency (@setViolations n ⌊α*n⌋₊) (fun v => δ*n ≤ v)) atTop (𝓝 1)) ∧
    (α = alphaVar →
      Tendsto (fun n : ℕ => meanPerVariable (@violations n ⌊α*n⌋₊) n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => meanPerVariable (@setViolations n ⌊α*n⌋₊) n) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε →
       Tendsto (fun n : ℕ => frequency (@violations n ⌊α*n⌋₊) (fun v => ε*n < v)) atTop (𝓝 0) ∧
       Tendsto (fun n : ℕ => frequency (@setViolations n ⌊α*n⌋₊) (fun v => ε*n < v)) atTop (𝓝 0)) := by
  let m := fun n : ℕ => ⌊α*n⌋₊
  have hc : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨hl,hu⟩ := h.2.2.1 m α hc
  obtain ⟨he,hv⟩ := h.2.2.2.1 m α hc
  exact ⟨hl,fun hh => ⟨(hu hh).1,(hu hh).2,hv hh⟩,fun hh => he hh.le⟩

def FiniteLog (ν : Survey) :=
  Integrable (fun x : Message => -Real.log (1-(x:ℝ))) (ν : Measure Message)

theorem survey_domain (ν : Survey) : FiniteLog ν ↔ ∃ y : Literal, law y = ν := by
  constructor
  · intro h
    have he : ∀ᵐ x : I ∂(ν : Measure Message).map embed, (x:ℝ) < 1 := by
      rw [ae_map_iff embed_meas.aemeasurable (measurableSet_lt measurable_subtype_coe measurable_const)]
      exact ae_of_all _ fun x => x.2.2
    have hf : Integrable L ((ν : Measure Message).map embed) :=
      (integrable_map_measure log_meas.aestronglyMeasurable embed_meas.aemeasurable).mpr h
    refine ⟨⟨_,Measure.isProbabilityMeasure_map embed_meas.aemeasurable,he,hf⟩,?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν : Measure Message).map embed).map clip = _
    rw [Measure.map_map clip_meas embed_meas,show clip ∘ embed = id from funext clip_embed,
      Measure.map_id]
  rintro ⟨y,rfl⟩
  have hf := y.property.2.2
  rw [← law_map y] at hf
  exact (integrable_map_measure log_meas.aestronglyMeasurable embed_meas.aemeasurable).mp hf

def requests (r : ℝ) (ν : Survey) : Measure I :=
  ENNReal.ofReal (3*r/2) •
    (((Measure.pi (fun _ : Fin 2 => (ν : Measure Message))).map (embed ∘ pair)).restrict
      {p : I | 0 < (p:ℝ)})

theorem requests_eq (r : ℝ) (y : Literal) :
    (generated r y).val = requests r (law y) := by
  have hp : Measurable pair := by unfold pair; fun_prop
  unfold generated omega requests
  dsimp only
  rw [warnings_eq,Direct.warnings,Measure.map_map embed_meas hp]
  norm_num
  rfl

theorem all_laws (h : Theorem_1_1) (g : Proposition_7_4) (ω : Intensity) :
    (ω.val ≠ 0 ∧ R3 ω = alphaVar) ↔
      ∃ ν : Survey, FiniteLog ν ∧
        (0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)) ∧
        (sides alphaVar ν).map output = (ν : Measure Message) ∧ Zero alphaVar ν ∧
        ω.val = requests alphaVar ν := by
  rw [g.2.1 ω]
  constructor
  · rintro ⟨y,hz,rfl⟩
    obtain ⟨hp,hf,hs⟩ := (zero_law h.2.1.1 y).mp hz
    exact ⟨law y,(survey_domain _).mpr ⟨y,rfl⟩,hp,hf,hs,requests_eq _ _⟩
  rintro ⟨ν,hν,hp,hf,hs,he⟩
  obtain ⟨y,rfl⟩ := (survey_domain ν).mp hν
  exact ⟨y,(zero_law h.2.1.1 y).mpr ⟨hp,hf,hs⟩,Subtype.ext (he.trans (requests_eq _ _).symm)⟩

theorem selected (g : Proposition_7_4) :
    ∃ (μ : ℕ → Survey) (ν : Survey) (ω : Intensity),
      Iterates alphaVar μ ∧ Tendsto μ atTop (𝓝 ν) ∧ Zero alphaVar ν ∧
      ω.val = requests alphaVar ν ∧ ω.val ≠ 0 ∧ R3 ω = alphaVar := by
  obtain ⟨_,μ,ν,hi,hc,hz⟩ := (g.1 alphaVar).mpr rfl
  obtain ⟨y,rfl,_,hp,he⟩ := g.2.2 μ ν hi hc
  exact ⟨μ,law y,generated alphaVar y,hi,hc,hz,requests_eq _ _,hp,he⟩

theorem printed_interval (h : Theorem_1_1) :
    |alphaVar - 4.26678429402444381061| < 0.000000000000000000004 ∧
    alphaVar ∈ Set.Ioo (4.20 : ℝ) 4.28 := by
  have hb := h.2.2.2.2
  constructor
  · norm_num at hb ⊢
    exact hb
  · rw [abs_lt] at hb
    constructor <;> linarith

private theorem minimum_zero {n : ℕ} (f : (Fin n → Bool) → ℕ) :
    minimum f = 0 ↔ ∃ b, f b = 0 := by
  simp only [minimum,← Nat.le_zero,Finset.inf'_le_iff,Finset.mem_univ,true_and]

theorem iid_zero {n m : ℕ} (F : Independent n m) : violations F = 0 ↔ Sat F := by
  simp [violations,minimum_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff,hit,Sat]

theorem set_zero {n m : ℕ} (F : Unordered n m) : setViolations F = 0 ↔ SetSat F := by
  simp [setViolations,minimum_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff,hit,SetSat]

theorem probabilities (n m : ℕ) :
    probability n m = frequency (@violations n m) (fun v => v = 0) ∧
    setProbability n m = frequency (@setViolations n m) (fun v => v = 0) := by
  constructor
  · have hc : Fintype.card (Independent n m) = (8*n.choose 3)^m := by
      unfold Independent
      rw [Fintype.card_fun,Fintype.card_fin,clause_card,Nat.mul_comm _ (2^3),show (2:ℕ)^3 = 8 by decide]
    simp only [probability,frequency,Nat.cast_eq_zero,iid_zero,hc,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  · have hc : Fintype.card (Unordered n m) = (8*n.choose 3).choose m := by
      unfold Unordered
      rw [Fintype.card_finset_len,clause_card,Nat.mul_comm _ (2^3),show (2:ℕ)^3 = 8 by decide]
    simp only [setProbability,frequency,Nat.cast_eq_zero,set_zero,hc]

#print axioms printed_interval
#print axioms iid_zero
#print axioms set_zero
#print axioms probabilities
#print axioms floor_models
#print axioms survey_domain
#print axioms requests_eq
#print axioms all_laws
#print axioms selected
end Random3SAT.Joint.PublicAudit
