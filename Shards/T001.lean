module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPanels.Proofs
import all TrackPanels.Proofs
public meta import TrackPanels.Proofs
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 1 "SPA.Global.three_input_tests._nativeDecide_1_1" `TrackPanels.passed001
