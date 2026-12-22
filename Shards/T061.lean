module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPower.T061
import all TrackPower.T061
public meta import TrackPower.T061
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 61 "ThreeSat.Packet.passed_right._nativeDecide_1_1" `TrackPower.Right.ok
