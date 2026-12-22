module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackMidpoint.RearReady
import all TrackMidpoint.RearReady
public meta import TrackMidpoint.RearReady
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 70 "ThreeSat.Radar.rearData_ready._nativeDecide_1_1" `TrackMidpoint.passed070
