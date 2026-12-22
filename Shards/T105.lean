module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackReference.BaseProof
import all TrackReference.BaseProof
public meta import TrackReference.BaseProof
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 105 "ThreeSat.Reference.checked_base._nativeDecide_1_1" `TrackReference.passed105
