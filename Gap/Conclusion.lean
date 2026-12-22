module
public import Gap.Low
import all Gap.Low
public import Gap.High
import all Gap.High
public import SurveyLink.Closing
import all SurveyLink.Closing
public import ThreeSat.Info.Endpoints
import all ThreeSat.Info.Endpoints
@[expose] public section


/-! Join the three regions, then characterize equality almost surely. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Gap

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Link

def Interior : Prop :=
  ∀ {E : Experiment}, E.prior = process.data.ν → E.Calibrated →
    5/1000 < Coordinate.H E.warning → 4/10000 < Curvature.shortfall E.warning →
    E.difference process.rate rSP ≤ -54/10^9

variable {E : Experiment}

theorem difference (mid : Interior) (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.difference process.rate rSP ≤ -(8/10^6)*distance E^2 := by
  rcases le_or_gt (Coordinate.H E.warning) (5/1000) with hb|hb
  · exact low hp h hb
  rcases le_or_gt (Curvature.shortfall E.warning) (4/10000) with ha|ha
  · exact high hp h ha
  have he := mid hp h hb ha
  linarith only [he,small hp h]

theorem value (mid : Interior) (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.value process.rate rSP ≤ -(8/10^6)*distance E^2 := by
  rw [Experiment.cancellation balanced hp]
  exact difference mid hp h

theorem equality (mid : Interior) (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.value process.rate rSP = 0 ↔
      (∀ᵐ p ∂E.law, X p = x p) ∨ (∀ᵐ p ∂E.law, X p = 0 ∨ X p = 1) := by
  rw [← E.blind_iff h,← E.hard_iff h]
  refine ⟨?_, Experiment.equality balanced hp h⟩
  intro he
  have hz : distance E ^ 2 = 0 := by
    have hu := value mid hp h
    linarith only [hu,he,sq_nonneg (distance E)]
  have hw : min E.explained E.hidden = 0 := sq_eq_zero_iff.mp hz
  rcases le_total E.explained E.hidden with hl|hl
  · exact Or.inl ((min_eq_left hl).symm.trans hw)
  exact Or.inr ((min_eq_right hl).symm.trans hw)

end ThreeSat.Gap
