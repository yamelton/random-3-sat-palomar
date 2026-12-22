module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point16
import all TrackPower.Point16
public meta import TrackPower.Point16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W16
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "16" band16.r band16.s

theorem bounded : TrackStair.Bounded band16 TrackPower.W16.prices := boundedData
#print axioms TrackStairBound.W16.bounded
end TrackStairBound.W16
