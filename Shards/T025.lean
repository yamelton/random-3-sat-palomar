module
public import Shards.Witness
import all Shards.Witness
public meta import Shards.Witness
public import TrackPanels.Seeds
import all TrackPanels.Seeds
public meta import TrackPanels.Seeds
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.viaDecision 25 "SPA.Global.domain_tests._nativeDecide_1_1" `TrackPanels.passed025
