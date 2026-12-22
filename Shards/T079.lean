module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackMidpoint.FrontOp
import all TrackMidpoint.FrontOp
public meta import TrackMidpoint.FrontOp
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 79 "ThreeSat.Radar.front_op._nativeDecide_1_1" `TrackMidpoint.passed079
