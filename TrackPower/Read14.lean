module
public import TrackSlope.PriceCheck
import all TrackSlope.PriceCheck
public meta import TrackSlope.PriceCheck
public import TrackPower.Point14
import all TrackPower.Point14
public meta import TrackPower.Point14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Priced.checkBand "14" ThreeSat.Window.band14

#print axioms TrackPower.W14.prepared
