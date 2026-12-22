module
public import TrackOrbitPanel.LowProof
import all TrackOrbitPanel.LowProof
public meta import TrackOrbitPanel.LowProof
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM <| OrbitPanel.proveLow 780 1040
