module
public import TrackReference.BasisRows
import all TrackReference.BasisRows
public meta import TrackReference.BasisRows
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackReference.BasisRows.setup `TrackReference.Basis
#print axioms TrackReference.Basis.ready
