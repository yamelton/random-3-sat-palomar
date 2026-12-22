module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackOrbitPanel.Suite3
import all TrackOrbitPanel.Suite3
public meta import TrackOrbitPanel.Suite3
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 24 "SPA.Global.three_entry_and_invariance._nativeDecide_1_1" `TrackPanels.passed024
