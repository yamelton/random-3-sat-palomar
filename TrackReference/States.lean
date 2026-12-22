module
public import TrackReference.Basis
import all TrackReference.Basis
public meta import TrackReference.Basis
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackReference.StatesMeta.certifySteps `TrackReference.Basis `TrackReference.History
#print axioms TrackReference.History.done
