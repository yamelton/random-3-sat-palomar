module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point17
import all TrackPower.Point17
public meta import TrackPower.Point17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W17
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "17" band17.r band17.s

theorem bounded : TrackStair.Bounded band17 TrackPower.W17.prices := boundedData
#print axioms TrackStairBound.W17.bounded
end TrackStairBound.W17
