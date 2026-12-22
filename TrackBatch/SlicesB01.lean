module
public import TrackBatch.WideTagged
import all TrackBatch.WideTagged
public meta import TrackBatch.WideTagged
public import TrackBatch.GridB1
import all TrackBatch.GridB1
public meta import TrackBatch.GridB1
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Wide.Generation.Tagged.generate false false true 0 22
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Slices.Generation.finish false false true
#print axioms TrackBatch.Slices.familyB01.ok
