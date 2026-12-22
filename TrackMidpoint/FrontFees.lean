module
public import TrackMidpoint.Mass
import all TrackMidpoint.Mass
public meta import TrackMidpoint.Mass
public import TrackMidpoint.FrontChecks
import all TrackMidpoint.FrontChecks
public meta import TrackMidpoint.FrontChecks
public import TrackMidpoint.Weights
import all TrackMidpoint.Weights
public meta import TrackMidpoint.Weights
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.charges false

theorem passed075 : decide (upper true frontData = true) = true :=
  decide_eq_true (upper_of_items front_items front_fees.paid_ok)

#print axioms front_fees
#print axioms passed075
end TrackMidpoint
