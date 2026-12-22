module
public import SurveyLink.Process
import all SurveyLink.Process
public import ThreeSat.Path.Main
import all ThreeSat.Path.Main
@[expose] public section


/-! The two squared sensitivity costs at the selected zero. -/

open MeasureTheory ThreeSat.Tree ThreeSat.Path Filter Topology
noncomputable section

namespace ThreeSat.Link

theorem path_decay : PathsDecay process :=
  decay process rate_bounds.1.le

theorem path_sum (k : Bool) :
    Summable fun d => ∫ s, paths process k d s ∂independent process k :=
  path_summable process rate_bounds.1.le (independent_ok process k)

end ThreeSat.Link
