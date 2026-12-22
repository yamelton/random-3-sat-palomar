module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPower.T077
import all TrackPower.T077
public meta import TrackPower.T077
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 77 "ThreeSat.Radar.frontData_run._nativeDecide_1_1" `TrackPower.Front.passed077
