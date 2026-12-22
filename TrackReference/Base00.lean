module
public import TrackReference.FastColumns
import all TrackReference.FastColumns
public meta import TrackReference.FastColumns
public import TrackReference.Basis
import all TrackReference.Basis
public meta import TrackReference.Basis
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackReference.FastColumns.prepare `TrackReference.Marked
run_cmd Lean.Elab.Command.liftCoreM <|
  TrackReference.FastColumns.run `TrackReference.Basis `TrackReference.Marked `TrackReference.BaseNumbers 256 0 1
