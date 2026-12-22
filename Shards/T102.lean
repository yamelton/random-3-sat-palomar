module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackReference.RunProof
import all TrackReference.RunProof
public meta import TrackReference.RunProof
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 102 "ThreeSat.Reference.checked_run._nativeDecide_1_1" `TrackReference.passed102
