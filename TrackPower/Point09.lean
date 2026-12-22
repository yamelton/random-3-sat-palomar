module
public import TrackPower.PointData
import all TrackPower.PointData
public meta import TrackPower.PointData
public import TrackReference.W09
import all TrackReference.W09
public meta import TrackReference.W09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackPower.Window.Gen.points "09" ThreeSat.Window.band09
