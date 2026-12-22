module
public import TrackPower.RearBase
import all TrackPower.RearBase
public meta import TrackPower.RearBase
public import TrackPower.Ribbon
import all TrackPower.Ribbon
public meta import TrackPower.Ribbon
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| ribbon `lo false true false 0 31
run_cmd Lean.Elab.Command.liftCoreM <| ribbon `mid false false false 31 273
