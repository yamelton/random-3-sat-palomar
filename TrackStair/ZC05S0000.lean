module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint05
import all TrackStair.ZPoint05
public meta import TrackStair.ZPoint05
public import TrackPower.Read05
import all TrackPower.Read05
public meta import TrackPower.Read05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z05" ThreeSat.Window.band05 #[1260,500,500,240,240,240,240,240,240,240,240,0,0,0,0,0] 0 980
