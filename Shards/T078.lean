module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackMidpoint.FrontReady
import all TrackMidpoint.FrontReady
public meta import TrackMidpoint.FrontReady
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 78 "ThreeSat.Radar.frontData_ready._nativeDecide_1_1" `TrackMidpoint.passed078
