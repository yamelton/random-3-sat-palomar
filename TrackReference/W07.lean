module
public import TrackReference.WindowEnd
import all TrackReference.WindowEnd
public meta import TrackReference.WindowEnd
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <|
  TrackReference.Windows.Build.certify "07" ThreeSat.Window.band07 4
#print axioms TrackReference.W07.grid_ok
#print axioms TrackReference.W07.bundle_ok
#print axioms TrackReference.W07.early
