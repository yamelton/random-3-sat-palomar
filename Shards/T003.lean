module
public import Shards.Witness
import all Shards.Witness
public meta import Shards.Witness
public import TrackPanels.Proofs
import all TrackPanels.Proofs
public meta import TrackPanels.Proofs
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.viaDecision 3 "_private.SPAnalysis.SmallRegions.0.SurveyPropagation.positive_first_tests._nativeDecide_1_1" `TrackPanels.passed003
