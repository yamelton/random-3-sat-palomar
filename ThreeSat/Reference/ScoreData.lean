module
public import CertifiedDecision
public import SatCalc.Log
import all SatCalc.Log
public meta import SatCalc.Log
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public meta import ThreeSat.Reference.Table
public import ThreeSat.Reference.Tensor
import all ThreeSat.Reference.Tensor
public meta import ThreeSat.Reference.Tensor
public import ThreeSat.Reference.Pair
import all ThreeSat.Reference.Pair
public meta import ThreeSat.Reference.Pair
@[expose] public section


/-! A direct integer score check. The two sides share the same scale. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


def scorePass (Q R : Rule) :=
  let v := FixedLog.site Q
  let c := FixedLog.clause R
  let a := mass Q ^ 2
  let b := FixedLog.total R (fun _ => 1)
  decide (10^23 * |10^20 * b * v - 2*426678429402444381061*a*c| ≤
    22 * 10^20 * a * b * FixedLog.prec)

theorem score_pass : scorePass fine (three atoms) := by record_decision
theorem fine_good : Good fine := good_sound (by record_decision)
theorem coarse_good : Good coarse := good_sound (by record_decision)
theorem fine_mass : 8*10^47 ≤ mass fine := by record_decision
theorem coarse_mass : 8*10^47 ≤ mass coarse := by record_decision

end ThreeSat.Reference
