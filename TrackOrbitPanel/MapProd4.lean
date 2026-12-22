module
public import TrackOrbitPanel.MapSource
import all TrackOrbitPanel.MapSource
public meta import TrackOrbitPanel.MapSource
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM <| OrbitPanel.productMaps 16 19
