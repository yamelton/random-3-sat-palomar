module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point18
import all TrackPower.Point18
public meta import TrackPower.Point18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W18
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "18" band18.r band18.s

theorem bounded : TrackStair.Bounded band18 TrackPower.W18.prices := boundedData
#print axioms TrackStairBound.W18.bounded
end TrackStairBound.W18
