module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint17
import all TrackStair.ZPoint17
public meta import TrackStair.ZPoint17
public import TrackPower.Read17
import all TrackPower.Read17
public meta import TrackPower.Read17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z17" ThreeSat.Window.band17 #[1080,720,540,540,540,360,360,360,180,180,180,180,180,180,180,180,180,180,180,180,0,0,0,0] 0 1500
