module
public import TrackBatch.WideTagged
import all TrackBatch.WideTagged
public meta import TrackBatch.WideTagged
public import TrackBatch.GridA1
import all TrackBatch.GridA1
public meta import TrackBatch.GridA1
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Wide.Generation.Tagged.generate true false true 0 64
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Slices.Generation.finish true false true
#print axioms TrackBatch.Slices.familyA01.ok
