module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPower.T060
import all TrackPower.T060
public meta import TrackPower.T060
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 60 "ThreeSat.Packet.passed_left._nativeDecide_1_1" `TrackPower.Left.ok
