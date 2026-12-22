module
public import TrackStairBound.Basis
import all TrackStairBound.Basis
public meta import TrackStairBound.Basis
public import TrackStair.Model
import all TrackStair.Model
public meta import TrackStair.Model
public import TrackPower.Point04
import all TrackPower.Point04
public meta import TrackPower.Point04
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
namespace TrackStairBound.W04
open ThreeSat.Window

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStairBound.Build.generate "04" band04.r band04.s

theorem bounded : TrackStair.Bounded band04 TrackPower.W04.prices := boundedData
#print axioms TrackStairBound.W04.bounded
end TrackStairBound.W04
