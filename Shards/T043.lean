module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackStability.TestJ
import all TrackStability.TestJ
public meta import TrackStability.TestJ
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 43 "_private.ThreeSat.Stability.Checks.0.ThreeSat.Stability.Check.checkedJ._nativeDecide_1_1" `TrackStability.passed043
