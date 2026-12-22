module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point20
import all TrackPower.Point20
public meta import TrackPower.Point20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W20
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "20" band20.r band20.s

theorem bounded : TrackStair.Bounded band20 TrackPower.W20.prices := boundedData
#print axioms TrackStairBound.W20.bounded
end TrackStairBound.W20
