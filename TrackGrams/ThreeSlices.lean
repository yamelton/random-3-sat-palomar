module
public import TrackGrams.ThreeFrames
import all TrackGrams.ThreeFrames
public meta import TrackGrams.ThreeFrames
public import TrackGrams.GramRows
import all TrackGrams.GramRows
public meta import TrackGrams.GramRows
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| SliceTable.three.plan.all SliceTable.three.make 388
#print axioms TrackGrams.ThreeSlices.valid
