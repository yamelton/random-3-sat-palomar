module
public import TrackSlope.PriceCheck
import all TrackSlope.PriceCheck
public meta import TrackSlope.PriceCheck
public import TrackPower.Point20
import all TrackPower.Point20
public meta import TrackPower.Point20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Priced.checkBand "20" ThreeSat.Window.band20

#print axioms TrackPower.W20.prepared
