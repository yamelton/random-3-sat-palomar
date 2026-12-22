module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point07
import all TrackPower.Point07
public meta import TrackPower.Point07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W07
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "07" band07.r band07.s

theorem bounded : TrackStair.Bounded band07 TrackPower.W07.prices := boundedData
#print axioms TrackStairBound.W07.bounded
end TrackStairBound.W07
