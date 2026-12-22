module
public import ThreeSat.PoissonTransfer
import all ThreeSat.PoissonTransfer
public import OAI.Probability.SATComputability.SupercriticalEnergy
import all OAI.Probability.SATComputability.SupercriticalEnergy
@[expose] public section


/-!
The transfer to ordinary random 3-SAT. The hypotheses here are stated about
explicit finite probability laws. They make no assumption on a SAT threshold
or on the behavior of the uniform formula.
-/

open OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open Filter

namespace ThreeSat

/-- Satisfiability with high probability strictly below the specified density.
The clauses have distinct variables, sampled with replacement across clauses. -/
def SatisfiableBelow (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < r →
    Tendsto (fun n : ℕ => properSATProbability n 3 ⌊c * n⌋₊) atTop (nhds 1)

def UnsatisfiableAbove (r : ℝ) : Prop :=
  ∀ c : ℝ, r < c →
    Tendsto (fun n : ℕ => properSATProbability n 3 ⌊c * n⌋₊) atTop (nhds 0)

def IsThreshold (r : ℝ) : Prop :=
  0 < r ∧ SatisfiableBelow r ∧ UnsatisfiableAbove r

theorem limit_isThreshold : IsThreshold (limitingCenter 3) :=
  ⟨limitingCenter_pos 3 (by decide), subcritical_limit 3 (by decide),
    supercritical_limit 3 (by decide)⟩

theorem CheapPlanting.lower {r : ℝ} (h : CheapPlanting r) : r ≤ limitingCenter 3 := by
  by_contra! hlt
  have hr : 0 < r := (limitingCenter_pos 3 (by decide)).trans hlt
  obtain ⟨ε, hε, he⟩ := relaxedPoissonMinimum_supercritical (a := ⟨r, hr.le⟩) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨n, hn, _, hsmall⟩ := CheapPlanting.small_energy (r := ⟨r, hr.le⟩) h hε N
  exact hsmall.not_ge (hN n hn)

theorem CheapPlanting.below {r : ℝ} (h : CheapPlanting r) : SatisfiableBelow r :=
  fun c hc hcr => subcritical_limit 3 (by decide) c hc (hcr.trans_le h.lower)

theorem WarningCriterion.lower {r : ℝ} (h : WarningCriterion r) :
    r ≤ limitingCenter 3 := h.cheap.lower

theorem WarningCriterion.below {r : ℝ} (h : WarningCriterion r) :
    SatisfiableBelow r := h.cheap.below

end ThreeSat
