module
public import Bypass21.WeightLayout
import all Bypass21.WeightLayout
public meta import Bypass21.WeightLayout
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Layout.symbolic 1 Bypass21.Build.Layout.fastName
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Layout.fastColumns 0 1450
#print axioms Bypass21.Columns.weights.extract.ok
