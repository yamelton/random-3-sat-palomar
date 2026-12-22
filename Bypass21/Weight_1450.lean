module
public import Bypass21.Build
import all Bypass21.Build
public meta import Bypass21.Build
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| Bypass21.Build.Prices.generate 1450 2893
