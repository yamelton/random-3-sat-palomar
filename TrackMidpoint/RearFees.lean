module
public import TrackMidpoint.Mass
import all TrackMidpoint.Mass
public meta import TrackMidpoint.Mass
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
public meta import TrackMidpoint.RearChecks
public import TrackMidpoint.Weights
import all TrackMidpoint.Weights
public meta import TrackMidpoint.Weights
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.charges true

theorem passed073 : decide (upper false rearData = true) = true :=
  decide_eq_true (upper_of_items rear_items rear_fees.paid_ok)

#print axioms rear_fees
#print axioms passed073
end TrackMidpoint
