module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint04
import all TrackStair.ZPoint04
public meta import TrackStair.ZPoint04
public import TrackPower.Read04
import all TrackPower.Read04
public meta import TrackPower.Read04
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z04" ThreeSat.Window.band04 #[1420,560,560,280,280,280,280,280,280,280,280,0,0,0,0,0,0,0] 0 1130
