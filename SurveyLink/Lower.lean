module
public import SurveyLink.Information
import all SurveyLink.Information
public import SurveyLink.Reduction
import all SurveyLink.Reduction
public import ThreeSat.Approximation.Criterion
import all ThreeSat.Approximation.Criterion
@[expose] public section


/-! The selected density. This theorem isolates the comparison at
the selected survey as an explicit hypothesis. -/

open OAI.FixedClauseThreshold

namespace ThreeSat.Link

theorem finite_approximation : Gain.Approximable process rSP :=
  Approximation.approximable rate_bounds.1.le rate_eq

theorem lower_of_comparison (h : Info.MomentComparison process rSP) :
    rSP ≤ limitingCenter 3 :=
  Approximation.lower rate_bounds.1.le rate_eq balanced h

theorem below_of_comparison (h : Info.MomentComparison process rSP) :
    SatisfiableBelow rSP :=
  Approximation.below rate_bounds.1.le rate_eq balanced h

theorem threshold_of_comparison (h : Info.MomentComparison process rSP) :
    limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  ⟨le_antisymm threshold_le_SP (lower_of_comparison h),
    positive, below_of_comparison h, unsatisfiable_above⟩

end ThreeSat.Link

