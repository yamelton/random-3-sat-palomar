module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackMidpoint.RearOp
import all TrackMidpoint.RearOp
public meta import TrackMidpoint.RearOp
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 69 "ThreeSat.Radar.rear_op._nativeDecide_1_1" `TrackMidpoint.passed069
