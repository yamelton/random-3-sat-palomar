module
public import TrackPower.Emit
import all TrackPower.Emit
public meta import TrackPower.Emit
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| phasesDef

