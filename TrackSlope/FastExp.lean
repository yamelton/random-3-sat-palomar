module
public import TrackSlope.ExpProgram
import all TrackSlope.ExpProgram
public meta import TrackSlope.ExpProgram
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Raw.programs `TrackSlope.fastGamma `TrackSlope.fastPositive
