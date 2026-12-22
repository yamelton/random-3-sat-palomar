module
public import TrackPower.FrontBase
import all TrackPower.FrontBase
public meta import TrackPower.FrontBase
public import TrackPower.Ribbon
import all TrackPower.Ribbon
public meta import TrackPower.Ribbon
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| ribbon `high11 true false true 4664 424
