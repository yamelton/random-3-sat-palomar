module
public import Shards.Witness
import all Shards.Witness
public meta import Shards.Witness
public import TrackGrams.T004
import all TrackGrams.T004
public meta import TrackGrams.T004
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.viaDecision 4 "SPA.Global.three_four_gram_blocks._nativeDecide_1_1" `TrackGrams.passed004
