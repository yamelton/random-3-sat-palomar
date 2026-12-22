module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackMidpoint.RearFees
import all TrackMidpoint.RearFees
public meta import TrackMidpoint.RearFees
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 73 "ThreeSat.Midpoint.paid_second._nativeDecide_1_1" `TrackMidpoint.passed073
