module
public import Bypass21.Weight_0000
import all Bypass21.Weight_0000
public meta import Bypass21.Weight_0000
public import Bypass21.Weight_1450
import all Bypass21.Weight_1450
public meta import Bypass21.Weight_1450
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Prices.finish 1450
#print axioms Bypass21.Rows.matrix.ok
