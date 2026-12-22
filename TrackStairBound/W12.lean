module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point12
import all TrackPower.Point12
public meta import TrackPower.Point12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W12
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "12" band12.r band12.s

theorem bounded : TrackStair.Bounded band12 TrackPower.W12.prices := boundedData
#print axioms TrackStairBound.W12.bounded
end TrackStairBound.W12
