module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point09
import all TrackPower.Point09
public meta import TrackPower.Point09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W09
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "09" band09.r band09.s

theorem bounded : TrackStair.Bounded band09 TrackPower.W09.prices := boundedData
#print axioms TrackStairBound.W09.bounded
end TrackStairBound.W09
