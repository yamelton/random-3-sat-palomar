module
public import SurveyLink.Panel
import all SurveyLink.Panel
public import ThreeSat.Stability.Verified
import all ThreeSat.Stability.Verified
@[expose] public section


/-!
The selected fixed point satisfies both tree stability tests. The first uses
the actual derivatives of the two update maps. The constants are γ = 7/25,
a = 2/5, and q = 99/100. This route does not use a trial residual or
a numerical approximation to the law of either sign field.
-/

open SurveyPropagation MeasureTheory Set

noncomputable section

namespace ThreeSat.Link

def data : Stability.Data where
  μ := (background : Measure Factor)
  ν := (survey : Measure Message)
  fixed := by
    have h := congrArg (fun x : Law => (x : Measure Message)) fixed
    exact h
  finite := cap.1
  inv := cap.2

instance dataBounds : data.Bounds :=
  ⟨certified_moments survey_mem, certified_field⟩

theorem stability : Stability.Stable data rate :=
  data.stable (by unfold Stability.β; linarith [rate_narrow.2]) mean_bounds

end ThreeSat.Link
