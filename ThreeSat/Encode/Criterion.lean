module
public import ThreeSat.Explore.Energy
import all ThreeSat.Explore.Energy
public import ThreeSat.Lower
import all ThreeSat.Lower
@[expose] public section


/-!
A sufficient condition stated entirely on templates and experiments.
There is no quantifier over random formulas, random graphs or their
asymptotics in the condition. All openings used in proving it have
already been sent to zero. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {T : Template}

open OAI.FixedClauseThreshold ThreeSat.Explore

def FiniteCriterion (r : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ (T : Template) (F : Format T)
    (w : T.L.X → Option Bool) (k : ℕ) (u D : ℝ),
    F.D.Readable ∧ Protected F w ∧ T.FixedBound D ∧ u ∈ Set.Ioo (0:ℝ) 1 ∧
    |clauseMass T - r * variableMass T| < δ * variableMass T ∧
    F.cost u + D < δ * variableMass T ∧ risk F w k < δ * variableMass T

namespace FiniteCriterion
variable {r : ℝ}

theorem approx (h : FiniteCriterion r) : Approximation r := by
  intro δ hδ
  obtain ⟨T,F,w,k,u,D,hr,hw,hf,hu,hd,hc,hs⟩ := h δ hδ
  exact ⟨T,F,u,D,risk F w k,hr,hw.energy k,hf,hu,hd,hc,hs⟩

theorem lower (h : FiniteCriterion r) : r ≤ limitingCenter 3 := h.approx.cheap.lower
theorem below (h : FiniteCriterion r) : SatisfiableBelow r := h.approx.cheap.below

end FiniteCriterion

end ThreeSat.Encode

