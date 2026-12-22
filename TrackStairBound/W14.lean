module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point14
import all TrackPower.Point14
public meta import TrackPower.Point14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W14
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "14" band14.r band14.s

theorem bounded : TrackStair.Bounded band14 TrackPower.W14.prices := boundedData
#print axioms TrackStairBound.W14.bounded
end TrackStairBound.W14
