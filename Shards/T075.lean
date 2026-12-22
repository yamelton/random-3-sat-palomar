module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackMidpoint.FrontFees
import all TrackMidpoint.FrontFees
public meta import TrackMidpoint.FrontFees
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 75 "ThreeSat.Midpoint.paid_first._nativeDecide_1_1" `TrackMidpoint.passed075
