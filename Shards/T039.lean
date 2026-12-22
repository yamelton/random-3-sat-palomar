module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackStability.TestI
import all TrackStability.TestI
public meta import TrackStability.TestI
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 39 "_private.ThreeSat.Stability.Checks.0.ThreeSat.Stability.Check.checkedI._nativeDecide_1_1" `TrackStability.passed039
