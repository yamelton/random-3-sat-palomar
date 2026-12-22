module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point06
import all TrackPower.Point06
public meta import TrackPower.Point06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W06
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "06" band06.r band06.s

theorem bounded : TrackStair.Bounded band06 TrackPower.W06.prices := boundedData
#print axioms TrackStairBound.W06.bounded
end TrackStairBound.W06
