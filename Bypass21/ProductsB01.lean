module
public import Bypass21.Transpose
import all Bypass21.Transpose
public meta import Bypass21.Transpose
public import TrackBatch.SlicesB01
import all TrackBatch.SlicesB01
public meta import TrackBatch.SlicesB01
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Product.solve false true 0 22
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Product.finish false true
#print axioms Bypass21.Product.familyB01.ok
