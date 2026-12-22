module
public import TrackSlope.PriceCheck
import all TrackSlope.PriceCheck
public meta import TrackSlope.PriceCheck
public import TrackPower.Point16
import all TrackPower.Point16
public meta import TrackPower.Point16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Priced.checkBand "16" ThreeSat.Window.band16

#print axioms TrackPower.W16.prepared
