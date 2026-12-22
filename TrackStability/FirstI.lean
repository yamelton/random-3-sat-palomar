module
public import TrackStability.Compiler
import all TrackStability.Compiler
public meta import TrackStability.Compiler
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  for i in [0:23] do TrackStability.Compiler.runRow i
