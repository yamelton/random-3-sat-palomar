module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPanels.Seeds
import all TrackPanels.Seeds
public meta import TrackPanels.Seeds
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 25 "SPA.Global.domain_tests._nativeDecide_1_1" `TrackPanels.passed025
