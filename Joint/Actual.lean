module
public import Joint.Agreement
import all Joint.Agreement
@[expose] public section


/-! No optimization over a restricted candidate family. The range is
unchanged when we quantify over all positive rates and finite-log laws. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology ENNReal
noncomputable section

namespace Random3SAT.Published
open Unified.Quotient Joint.PublicAudit
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem input_of_measure {w : Intensity} (hw : w.val ≠ 0) :
    ∃ x : Input, intensity x = w.val := by
  change w.val ∈ range intensity
  rw [intensities]
  exact ⟨w,hw,rfl⟩

theorem range_eq : range R = Joint.PoissonValues := by
  rw [Joint.poisson_values]
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,hw,h⟩ := representation x
    exact ⟨w,hw,quotient hw h⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨x,h⟩ := input_of_measure hw
  exact ⟨x,quotient hw h⟩

theorem alpha_eq : alpha = Joint.alphaVar := by
  rw [alpha,range_eq,Joint.alpha_formula]

theorem theorem_of_joint (h : Joint.Theorem_1_1) : Theorem_1_1 := by
  rw [Theorem_1_1,alpha_eq,range_eq]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(printed_interval h).1⟩

theorem iff_minimizer (h : Joint.Theorem_1_1) (g : Joint.Proposition_7_4) (x : Input) :
    R x = alpha ↔ ∃ ν : Survey, ZeroLaw alpha ν ∧ intensity x = requests alpha ν := by
  obtain ⟨w,hw,hx⟩ := representation x
  rw [alpha_eq,hx,quotient hw hx]
  constructor
  · intro hm
    obtain ⟨ν,hf,hp,he,hz,hq⟩ := (all_laws h g w).mp ⟨hw,hm⟩
    exact ⟨ν,⟨hf,hp,he,hz⟩,hq⟩
  rintro ⟨ν,⟨hf,hp,he,hz⟩,hq⟩
  exact ((all_laws h g w).mpr ⟨ν,hf,hp,he,hz,hq⟩).2

/-- Every qualifying fixed law produces an admissible input, even
before it is compared with other candidates at the threshold. -/
theorem generated_input {r : ℝ} (hr : 0 < r) (ν : Survey) (hν : ZeroLaw r ν) :
    ∃ x : Input, intensity x = requests r ν ∧ R x = r := by
  obtain ⟨hl,hp,hf,hz⟩ := hν
  obtain ⟨y,rfl⟩ := (survey_domain ν).mp hl
  have hy := (Joint.zero_law hr y).mpr ⟨hp,hf,hz⟩
  obtain ⟨hw,he⟩ := Joint.at_zero hr hy
  obtain ⟨x,hx⟩ := input_of_measure hw
  exact ⟨x,hx.trans (requests_eq _ _),(quotient hw hx).trans he⟩

theorem prop_of_joint (h : Joint.Theorem_1_1) (g : Joint.Proposition_7_4) :
    Proposition_7_4 := by
  refine ⟨?_,iff_minimizer h g,?_,?_⟩
  · rw [alpha_eq]
    exact g.1
  · rw [alpha_eq]
    exact generated_input h.2.1.1
  rw [alpha_eq]
  intro μ ν hi hc
  obtain ⟨y,rfl,hy,hw,he⟩ := g.2.2 μ ν hi hc
  obtain ⟨hp,hf,hz⟩ := (Joint.zero_law h.2.1.1 y).mp hy
  obtain ⟨x,hx⟩ := input_of_measure hw
  exact ⟨⟨(survey_domain _).mpr ⟨y,rfl⟩,hp,hf,hz⟩,x,
    hx.trans (requests_eq _ _),(quotient hw hx).trans he⟩

theorem selected_witness (h : Proposition_7_4) :
    ∃ (μ : ℕ → Survey) (ν : Survey) (x : Input),
      Iterates alpha μ ∧ Tendsto μ atTop (𝓝 ν) ∧ ZeroLaw alpha ν ∧
      intensity x = requests alpha ν ∧ R x = alpha := by
  obtain ⟨_,μ,ν,hi,hc,_⟩ := (h.1 alpha).mpr rfl
  obtain ⟨hz,x,hx,he⟩ := h.2.2.2 μ ν hi hc
  exact ⟨μ,ν,x,hi,hc,hz,hx,he⟩

open Joint in
theorem floor_models (h : Theorem_1_1) (α : ℝ) (ha : 0 ≤ α) :
    (α < alpha →
      Tendsto (fun n : ℕ => probability n ⌊α*n⌋₊) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => setProbability n ⌊α*n⌋₊) atTop (𝓝 1)) ∧
    (alpha < α →
      Tendsto (fun n : ℕ => probability n ⌊α*n⌋₊) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => setProbability n ⌊α*n⌋₊) atTop (𝓝 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
       Tendsto (fun n : ℕ => frequency (@violations n ⌊α*n⌋₊) (fun v => δ*n ≤ v)) atTop (𝓝 1) ∧
       Tendsto (fun n : ℕ => frequency (@setViolations n ⌊α*n⌋₊) (fun v => δ*n ≤ v)) atTop (𝓝 1)) ∧
    (α = alpha →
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

theorem of_joint (H : Joint.Theorem_1_1 ∧ Joint.Proposition_7_4) :
    Theorem_1_1 ∧ Proposition_7_4 :=
  ⟨theorem_of_joint H.1,prop_of_joint H.1 H.2⟩

end Random3SAT.Published

