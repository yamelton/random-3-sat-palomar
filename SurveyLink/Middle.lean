module
public import SurveyLink.Uninformative
import all SurveyLink.Uninformative
@[expose] public section


/-! The only remaining interval for the information comparison. -/
open OAI.FixedClauseThreshold ThreeSat.Info

namespace ThreeSat.Link

def Middle : Prop :=
  ∀ (E : Experiment) (hp : E.prior = process.data.ν) (h : E.Calibrated),
    5/1000 < Coordinate.H E.warning →
    4/10000 < Curvature.shortfall E.warning →
    E.difference process.rate rSP ≤ 0

theorem comparison_of_middle (hm : Middle) : MomentComparison process rSP := by
  intro E hp h
  rw [← Experiment.difference_eq]
  rcases le_or_gt (Coordinate.H E.warning) (5/1000) with hb|hb
  · exact polarized_region hp h hb
  rcases le_or_gt (Curvature.shortfall E.warning) (4/10000) with ha|ha
  · exact uninformative_region hp h ha
  exact hm E hp h hb ha

theorem threshold_of_middle (hm : Middle) :
    limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  threshold_of_comparison (comparison_of_middle hm)

end ThreeSat.Link
