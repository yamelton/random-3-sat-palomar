module
public import TrackSlope.PriceSegments
import all TrackSlope.PriceSegments
public meta import TrackSlope.PriceSegments
public import TrackSlope.PriceCert
import all TrackSlope.PriceCert
public meta import TrackSlope.PriceCert
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <| TrackSlope.Priced.blocks 46 20
