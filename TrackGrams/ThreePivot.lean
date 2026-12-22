module
public import TrackGrams.ThreeEntries
import all TrackGrams.ThreeEntries
public meta import TrackGrams.ThreeEntries
public import TrackGrams.Ready
import all TrackGrams.Ready
public meta import TrackGrams.Ready
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM Build.three.schurAll
#print axioms TrackGrams.ThreePivot.valid
