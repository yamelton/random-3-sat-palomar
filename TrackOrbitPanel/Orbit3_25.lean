module
public import TrackOrbitPanel.QuickRun
import all TrackOrbitPanel.QuickRun
public meta import TrackOrbitPanel.QuickRun
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM <| OrbitPanel.Speed.provePanels 3 25 26
