module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackReference.ScoreProof
import all TrackReference.ScoreProof
public meta import TrackReference.ScoreProof
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 114 "ThreeSat.Reference.score_pass._nativeDecide_1_1" `TrackReference.passed114
