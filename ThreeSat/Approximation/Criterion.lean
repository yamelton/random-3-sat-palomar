module
public import ThreeSat.Approximation.Paths
import all ThreeSat.Approximation.Paths
public import ThreeSat.Gain.Criterion
import all ThreeSat.Gain.Criterion
@[expose] public section


/-! No finite approximation hypothesis is needed. The remaining
inequality is between two real series for the infinite process. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


variable {T : Process} {r : ℝ} (hr : 63/10 ≤ (T.rate:ℝ)) (he : (T.rate:ℝ) = 3*r/2)
include hr he

theorem approximable : Gain.Approximable T r := by
  obtain ⟨A⟩ := construct T (by linarith)
  refine ⟨A.S,Degree.envelope (width T),Path.ratio T,?_,A.standard⟩
  have hh := A.prepared hr
  rwa [show width T / 3 = r by unfold width; linarith] at hh

theorem lower (hz : Info.Balanced T r) (hc : Info.MomentComparison T r) :
    r ≤ OAI.FixedClauseThreshold.limitingCenter 3 :=
  Gain.lower (approximable hr he) hz ((Info.comparison_iff T r).mpr hc)

theorem below (hz : Info.Balanced T r) (hc : Info.MomentComparison T r) :
    SatisfiableBelow r :=
  Gain.below (approximable hr he) hz ((Info.comparison_iff T r).mpr hc)

end ThreeSat.Approximation

