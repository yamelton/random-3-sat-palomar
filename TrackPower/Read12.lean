module
public import TrackSlope.PriceCheck
import all TrackSlope.PriceCheck
public meta import TrackSlope.PriceCheck
public import TrackPower.Point12
import all TrackPower.Point12
public meta import TrackPower.Point12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Priced.checkBand "12" ThreeSat.Window.band12

#print axioms TrackPower.W12.prepared
