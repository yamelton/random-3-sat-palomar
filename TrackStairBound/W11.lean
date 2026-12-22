module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point11
import all TrackPower.Point11
public meta import TrackPower.Point11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W11
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "11" band11.r band11.s

theorem bounded : TrackStair.Bounded band11 TrackPower.W11.prices := boundedData
#print axioms TrackStairBound.W11.bounded
end TrackStairBound.W11
