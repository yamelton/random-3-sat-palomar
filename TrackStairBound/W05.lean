module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point05
import all TrackPower.Point05
public meta import TrackPower.Point05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W05
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "05" band05.r band05.s

theorem bounded : TrackStair.Bounded band05 TrackPower.W05.prices := boundedData
#print axioms TrackStairBound.W05.bounded
end TrackStairBound.W05
