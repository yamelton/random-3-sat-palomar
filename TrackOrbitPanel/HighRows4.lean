module
public import TrackOrbitPanel.HighProof
import all TrackOrbitPanel.HighProof
public meta import TrackOrbitPanel.HighProof
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM <| OrbitPanel.proveHigh 1024 1216
