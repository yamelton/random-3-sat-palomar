module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point08
import all TrackPower.Point08
public meta import TrackPower.Point08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W08
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "08" band08.r band08.s

theorem bounded : TrackStair.Bounded band08 TrackPower.W08.prices := boundedData
#print axioms TrackStairBound.W08.bounded
end TrackStairBound.W08
