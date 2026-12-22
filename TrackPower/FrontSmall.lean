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

run_cmd Lean.Elab.Command.liftCoreM <| ribbon `lo true true false 0 31
run_cmd Lean.Elab.Command.liftCoreM <| ribbon `mid true false false 31 273
