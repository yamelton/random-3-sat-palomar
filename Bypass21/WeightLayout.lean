module
public import Bypass21.WeightMatrix
import all Bypass21.WeightMatrix
public meta import Bypass21.WeightMatrix
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Layout.prepare 64
#print axioms Bypass21.Columns.weights.rows.ok
#print axioms Bypass21.Columns.weights.sum.ok
