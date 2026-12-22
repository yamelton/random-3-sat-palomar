module
public import Bypass21.Transpose
import all Bypass21.Transpose
public meta import Bypass21.Transpose
public import TrackBatch.SlicesB11
import all TrackBatch.SlicesB11
public meta import TrackBatch.SlicesB11
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Product.solve true true 0 22
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Product.finish true true
#print axioms Bypass21.Product.familyB11.ok
