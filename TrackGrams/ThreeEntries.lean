module
public import TrackGrams.ThreeLane
import all TrackGrams.ThreeLane
public meta import TrackGrams.ThreeLane
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| Lane.buildMatrix Build.three
#print axioms TrackGrams.ThreeEntries.valid
