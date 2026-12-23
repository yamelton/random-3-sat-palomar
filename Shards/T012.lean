module
public import Shards.Witness
import all Shards.Witness
public meta import Shards.Witness
public import TrackGrams.T012
import all TrackGrams.T012
public meta import TrackGrams.T012
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.viaDecision 12 "SPA.Global.Reference.all_matrices_checked._nativeDecide_1_1" `TrackGrams.passed012
