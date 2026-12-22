module
public import TrackStair.Supplement
import all TrackStair.Supplement
public meta import TrackStair.Supplement
public import TrackPower.Point06
import all TrackPower.Point06
public meta import TrackPower.Point06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.addPieces "Z06" ThreeSat.Window.band06 #[1200,480,480,240,240,240,240,240,240,240,240,0,0,0,0]
