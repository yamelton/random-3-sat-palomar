module
public import TrackSlope.PriceBase
import all TrackSlope.PriceBase
public meta import TrackSlope.PriceBase
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Price.Build.data `TrackSlope.Price.heights `TrackSlope.Price.words
