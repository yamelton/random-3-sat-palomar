module
public import SurveyLink.Zero
import all SurveyLink.Zero
public import ThreeSat.Encode.Criterion
import all ThreeSat.Encode.Criterion
@[expose] public section


/-! The selected zero and the remaining template criterion. -/
open OAI.FixedClauseThreshold
namespace ThreeSat.Link

theorem threshold_of_templates (h : Encode.FiniteCriterion rSP) :
    limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  ⟨le_antisymm threshold_le_SP h.lower, positive, h.below, unsatisfiable_above⟩

end ThreeSat.Link
