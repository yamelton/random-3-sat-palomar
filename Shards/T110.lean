module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackReference.NormProof
import all TrackReference.NormProof
public meta import TrackReference.NormProof
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 110 "ThreeSat.Reference.norm_check._nativeDecide_1_1" `TrackReference.passed110
