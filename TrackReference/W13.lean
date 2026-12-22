module
public import TrackReference.WindowEnd
import all TrackReference.WindowEnd
public meta import TrackReference.WindowEnd
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <|
  TrackReference.Windows.Build.certify "13" ThreeSat.Window.band13 4
#print axioms TrackReference.W13.grid_ok
#print axioms TrackReference.W13.bundle_ok
#print axioms TrackReference.W13.early
