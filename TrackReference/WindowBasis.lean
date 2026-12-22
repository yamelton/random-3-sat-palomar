module
public import TrackReference.WindowMake
import all TrackReference.WindowMake
public meta import TrackReference.WindowMake
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackReference.Windows.Build.setup `TrackReference.Windows.Basis
#print axioms TrackReference.Windows.Basis.ready
