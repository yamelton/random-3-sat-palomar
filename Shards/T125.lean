module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackBatch.Distinct
import all TrackBatch.Distinct
public meta import TrackBatch.Distinct
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 125 "ThreeSat.Discount.clean._nativeDecide_1_1" `TrackBatch.passed125
