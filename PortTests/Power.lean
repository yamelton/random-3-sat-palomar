module
public import TrackPower.Blocks
import all TrackPower.Blocks
public meta import TrackPower.Blocks
public import TrackPower.PowerPlan
import all TrackPower.PowerPlan
public meta import TrackPower.PowerPlan
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false
open TrackPower.Make TrackPower.PowerPlan.Build Lean

/-! Check the same negative, middle and high samples with both rules. -/
run_cmd Lean.Elab.Command.liftCoreM do
  for a in [true,false] do
    for (neg,b,k) in [(true,false,15),(false,false,180),(false,true,0),
         (false,true,if a then 3200 else 1700),(false,true,if a then 6783 else 3183)] do
      let nm := Name.num (tag a ++ `test) k
      let originalP := mkApp2 (mkConst ``TrackPower.run) (original a neg) (bool b)
      proveRange (nm ++ `before) originalP k 1 1
      proveRange (nm ++ `after) (predicate a neg b) k 1 1

#print axioms TrackPower.Left.positive.correct
#print axioms TrackPower.Left.negative.correct
#print axioms TrackPower.Right.positive.correct
#print axioms TrackPower.Right.negative.correct
