module
public import TrackStair.Supplement
import all TrackStair.Supplement
public meta import TrackStair.Supplement
public import TrackPower.Point03
import all TrackPower.Point03
public meta import TrackPower.Point03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.addPieces "Z03" ThreeSat.Window.band03 #[1460,640,480,320,320,320,160,160,160,160,160,160,160,0,0,0,0,0,0,0,0]
