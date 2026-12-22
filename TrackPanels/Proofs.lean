module
public import TrackPanels.Seeds
import all TrackPanels.Seeds
public import TrackPanels.Group
import all TrackPanels.Group
public import TrackPanels.Cap
import all TrackPanels.Cap
@[expose] public section


/-! Closed evidence for the original panel checks. -/
namespace TrackPanels
open SPA.Global
open private SurveyPropagation.positiveFirst from SPAnalysis.SmallRegions

theorem passed001 :
    decide ((List.range 40).all (panelInputTest 3) = true) = true :=
  decide_eq_true (v3.inputs verifiedProfile)

theorem passed002 :
    decide ((List.range 16).all (panelInputTest 4) = true) = true :=
  decide_eq_true (v4.inputs verifiedProfile)

theorem passed003 :
    decide ((List.range 40).all (SurveyPropagation.positiveFirst 3) = true ∧
      (List.range 16).all (SurveyPropagation.positiveFirst 4) = true) = true :=
  decide_eq_true ⟨v3.positive verifiedProfile,v4.positive verifiedProfile⟩

#print axioms passed001
#print axioms passed002
#print axioms passed003
#print axioms passed025
#print axioms passed098
end TrackPanels
