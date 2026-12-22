module
public import SurveyLink.Sensitivity
import all SurveyLink.Sensitivity
public import ThreeSat.Info.Series
import all ThreeSat.Info.Series
@[expose] public section


/-! At the selected zero the real series equals the actual information functional. -/

open MeasureTheory ThreeSat.Tree ThreeSat.Info
noncomputable section

namespace ThreeSat.Link

theorem balanced : Info.Balanced process rSP := by
  have he : secondCost process = clauseCost survey := (clause_expansion survey cap.1).tsum_eq
  unfold Info.Balanced
  rw [he]
  exact balance

theorem information_series {E : Experiment} (hp : E.prior = process.data.ν) :
    HasSum (delta process.rate rSP E.c) (E.value process.rate rSP) :=
  E.value_series balanced hp

theorem information_of_moment_comparison (h : MomentComparison process rSP) :
    Information process rSP := h.information balanced

end ThreeSat.Link
