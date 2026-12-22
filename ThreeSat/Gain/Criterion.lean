module
public import ThreeSat.Gain.Limit
import all ThreeSat.Gain.Limit
public import ThreeSat.Alarm.Peels
import all ThreeSat.Alarm.Peels
@[expose] public section


/-! A sufficient condition involving only a finite approximation of
the survey process and the information inequality. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open Tree OAI.FixedClauseThreshold

theorem finite_limit {S : ℕ → Scheme} {r B τ : ℝ} {T : Process}
    (h : Prepared S r B τ) (hs : Standard S T)
    (hz : Balanced T r) (hc : Comparison T r) : LocalCriterion r := by
  obtain ⟨m,hm,hu⟩ := h.diagonal
  have he := hs.subsequence hm
  exact hu.criterion (Alarm.peels_of_standard hu he)
    (Binary.controls_of_scalar hu (scalar hu he hz hc))

def Approximable (T : Process) (r : ℝ) :=
  ∃ (S : ℕ → Scheme) (B τ : ℝ), Prepared S r B τ ∧ Standard S T

theorem lower {r : ℝ} {T : Process}
    (h : Approximable T r) (hz : Balanced T r) (hc : Comparison T r) :
    r ≤ limitingCenter 3 := by
  obtain ⟨_,_,_,ha,hb⟩ := h
  exact (finite_limit ha hb hz hc).lower

theorem below {r : ℝ} {T : Process}
    (h : Approximable T r) (hz : Balanced T r) (hc : Comparison T r) :
    SatisfiableBelow r := by
  obtain ⟨_,_,_,ha,hb⟩ := h
  exact (finite_limit ha hb hz hc).below

end ThreeSat.Gain


