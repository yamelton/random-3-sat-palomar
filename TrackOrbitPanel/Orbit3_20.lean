module
public import TrackOrbitPanel.Direct
import all TrackOrbitPanel.Direct
public meta import TrackOrbitPanel.Direct
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM <| OrbitPanel.Speed.ColumnLists.provePanels 3 20 21
