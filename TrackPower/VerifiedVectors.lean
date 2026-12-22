module
public import TrackPower.Encode
import all TrackPower.Encode
public meta import TrackPower.Encode
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM <| TrackPower.Moment.Generate.inputs 2

#print axioms TrackPower.Moment.C.ok
#print axioms TrackPower.Moment.R.ok
