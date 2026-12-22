module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point15
import all TrackPower.Point15
public meta import TrackPower.Point15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W15
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "15" band15.r band15.s

theorem bounded : TrackStair.Bounded band15 TrackPower.W15.prices := boundedData
#print axioms TrackStairBound.W15.bounded
end TrackStairBound.W15
