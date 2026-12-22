module
public import Bypass21.WeightColsA
import all Bypass21.WeightColsA
public meta import Bypass21.WeightColsA
public import Bypass21.WeightColsB
import all Bypass21.WeightColsB
public meta import Bypass21.WeightColsB
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM Bypass21.Build.Layout.finish
#print axioms Bypass21.Columns.weights.ok
