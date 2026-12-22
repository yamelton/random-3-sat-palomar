module
public import Shards.Bridge
import all Shards.Bridge
public meta import Shards.Bridge
public import TrackPanels.Cap
import all TrackPanels.Cap
public meta import TrackPanels.Cap
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.evidence 98 "_private.SurveyLink.Probe.0.ThreeSat.Link.checked_heads._nativeDecide_1_1" `TrackPanels.passed098
