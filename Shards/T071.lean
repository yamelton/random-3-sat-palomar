module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPower.T071
import all TrackPower.T071
public meta import TrackPower.T071
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 71 "ThreeSat.Radar.rearData_run._nativeDecide_1_1" `TrackPower.Rear.passed071
