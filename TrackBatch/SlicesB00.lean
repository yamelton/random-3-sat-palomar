module
public import TrackBatch.GridB0
import all TrackBatch.GridB0
public meta import TrackBatch.GridB0
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Wide.Generation.generate false false false 0 22
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Slices.Generation.finish false false false
#print axioms TrackBatch.Slices.familyB00.ok
