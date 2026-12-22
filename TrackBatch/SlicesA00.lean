module
public import TrackBatch.GridA0
import all TrackBatch.GridA0
public meta import TrackBatch.GridA0
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Wide.Generation.generate true false false 0 64
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Slices.Generation.finish true false false
#print axioms TrackBatch.Slices.familyA00.ok
