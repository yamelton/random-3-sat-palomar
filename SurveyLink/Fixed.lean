module
public import SurveyLink.Lower
import all SurveyLink.Lower
public import ThreeSat.Extremum.Maximum
import all ThreeSat.Extremum.Maximum
@[expose] public section


/-! It suffices to check stationary experiments away from full revelation.
The additional restriction is a theorem for every maximizer. -/

open OAI.FixedClauseThreshold ThreeSat.Stability ThreeSat.Info

namespace ThreeSat.Link

theorem upper_rate : 2*(process.rate:ℝ) ≤ β := by
  change 2*(rate:ℝ) ≤ β
  unfold β
  linarith [rate_narrow.2]

theorem near_revelation {E : Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) (he : E.hidden ≤ 1/10^8) :
    E.difference process.rate rSP ≤ - (process.rate:ℝ) * E.cost / 250 :=
  Thin.polar h hp upper_rate rate_eq he

theorem threshold_of_fixed (h : Extremum.FixedComparison process rSP) :
    limitingCenter 3 = rSP ∧ IsThreshold rSP :=
  threshold_of_comparison (Extremum.sufficient rate_eq
    (lt_trans (by norm_num) rate_bounds.1) upper_rate balanced h)

end ThreeSat.Link

