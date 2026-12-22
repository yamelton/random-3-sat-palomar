module
public import TrackSlope.PriceCheck
public meta import TrackSlope.PriceCheck
public import TrackPower.Point10
public meta import TrackPower.Point10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Priced.checkBand "10" ThreeSat.Window.band10

#print axioms TrackPower.W10.prepared
