module
public import SurveyLink.Window
import all SurveyLink.Window
public import ThreeSat.Windows.Certificate
import all ThreeSat.Windows.Certificate
@[expose] public section


/-! Applying a verified cover to the actual law selected by survey
propagation. Both other regions have separate estimates. -/

namespace ThreeSat.Link

theorem context {E : Info.Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) : Window.Context E process rSP :=
  ⟨window hp h, processBounds, anchor_table hp, ⟨densities, canonical⟩, rate_eq, balanced⟩

theorem from_cover (h : Window.Proved 500000 19868512) : Middle := by
  intro E hp hc hlo hhi
  have hw := context hp hc
  refine (h hw ?_).trans (by norm_num)
  refine ⟨?_, hw.data.upper hhi⟩
  rw [Limit.atH_eq, Int.cast_ofNat]
  linarith only [hlo]

end ThreeSat.Link
