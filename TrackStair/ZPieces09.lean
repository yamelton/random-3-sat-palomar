module
public import TrackStair.Supplement
import all TrackStair.Supplement
public meta import TrackStair.Supplement
public import TrackPower.Point09
import all TrackPower.Point09
public meta import TrackPower.Point09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.addPieces "Z09" ThreeSat.Window.band09 #[1100,660,660,440,220,220,220,220,220,220,0,0,0]
