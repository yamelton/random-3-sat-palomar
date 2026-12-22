module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point03
import all TrackPower.Point03
public meta import TrackPower.Point03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W03
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "03" band03.r band03.s

theorem bounded : TrackStair.Bounded band03 TrackPower.W03.prices := boundedData
#print axioms TrackStairBound.W03.bounded
end TrackStairBound.W03
