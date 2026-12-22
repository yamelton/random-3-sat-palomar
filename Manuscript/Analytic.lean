module
public import Manuscript.Limits
import all Manuscript.Limits
public import Manuscript.Balance
import all Manuscript.Balance
public import Criterion
import all Criterion
public import Direct.Upper
import all Direct.Upper
public import Direct.Examples
import all Direct.Examples
public import Direct.Conditioning
import all Direct.Conditioning
@[expose] public section


/-! All analytical consequences for a law meeting the single-density
criterion. This file does not use any of the closed numerical tests. -/

namespace Random3SAT

theorem general_consequences (r : ℝ) (ν : Survey) (h : GeneralHypotheses r ν) :
    Threshold r ∧ Sampling r ∧ EnergyTransition r := by
  have ht := general_criterion r ν h
  exact ⟨ht, sampling_of_threshold ht, energy_of_threshold ht⟩

theorem analytic : Analytic := by
  intro r ν h
  obtain ⟨ht,hs,he⟩ := general_consequences r ν h
  exact ⟨ht,hs,he,general_variational r ν h,general_tests r ν h⟩

theorem consequences (r : ℝ) (ν : Survey) (h : Hypotheses r ν) :
    Threshold r ∧ Sampling r ∧ EnergyTransition r :=
  general_consequences r ν h.general

theorem event_criterion (r : ℝ) (hr : 0 ≤ r) :
    ThreeSat.Subexponential r ↔ ThreeSat.CheapPlanting r := by
  have ht := (threshold_iff _).mpr ThreeSat.limit_isThreshold
  rw [subexponential_iff ht hr, cheap_iff ht hr]

theorem subexponential (r : ℝ) (ν : Survey) (h : Hypotheses r ν) :
    ThreeSat.Subexponential r :=
  (subexponential_iff (criterion r ν h) ((criterion r ν h).1.le)).mpr le_rfl

end Random3SAT
