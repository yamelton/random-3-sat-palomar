module
public import TrackTint.Sequence
import all TrackTint.Sequence
public meta import TrackTint.Sequence
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

run_cmd Lean.Elab.Command.liftCoreM do
  TrackTint.Build.streamMarks `TrackTint.markTable `TrackTint.mark_ok

#print axioms TrackTint.mark_ok
