module
public import TrackReference.Base00
import all TrackReference.Base00
public meta import TrackReference.Base00
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <|
  TrackReference.FastColumns.run `TrackReference.Basis `TrackReference.Marked `TrackReference.BaseNumbers 256 1 38
run_cmd Lean.Elab.Command.liftCoreM <|
  TrackReference.Columns.all `TrackReference.BaseNumbers `TrackReference.BaseNumbers.done
#print axioms TrackReference.BaseNumbers.done
