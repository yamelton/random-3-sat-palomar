module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackReference.GapProof
import all TrackReference.GapProof
public meta import TrackReference.GapProof
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 101 "ThreeSat.Reference.gap_check._nativeDecide_1_1" `TrackReference.passed101
