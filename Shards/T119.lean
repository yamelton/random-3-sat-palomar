module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackTint.Test119
import all TrackTint.Test119
public meta import TrackTint.Test119
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 119 "ThreeSat.Tint.paid_shade._nativeDecide_1_1" `TrackTint.passed119
