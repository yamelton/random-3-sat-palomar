module
public import Criterion.Pair
import all Criterion.Pair
public import SurveyLink.Stability
import all SurveyLink.Stability
public import ThreeSat.Tree.Decay
import all ThreeSat.Tree.Decay
@[expose] public section


/-! The exact support recursion at the selected zero. -/

open MeasureTheory SurveyPropagation ThreeSat.Tree Filter Topology
noncomputable section

namespace ThreeSat.Link

def process : Process where
  data := data
  rate := rate
  upper := rate_bounds.2.le.trans (by norm_num)
  stable := stability.flexible
  field_mean := by
    refine data.fields.1.2.trans (le_trans ?_ mean_bounds.1.le)
    norm_num [Stability.fu]
  signs := by
    change mix rate (((survey : Measure Message).prod (survey : Measure Message)).map strength)
      signOutput = _
    rw [product_two]
    rfl

instance processBounds : process.data.Bounds := dataBounds

theorem support_decay : Tendsto (fun n => (layer process n).D) atTop (𝓝 0) :=
  support_vanish process

theorem conditional_decay : Tendsto (fun n => (layer process n).S) atTop (𝓝 0) :=
  conditional_vanish process

end ThreeSat.Link
