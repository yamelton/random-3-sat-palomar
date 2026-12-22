module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point10
import all TrackPower.Point10
public meta import TrackPower.Point10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W10
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "10" band10.r band10.s

theorem bounded : TrackStair.Bounded band10 TrackPower.W10.prices := boundedData
#print axioms TrackStairBound.W10.bounded
end TrackStairBound.W10
