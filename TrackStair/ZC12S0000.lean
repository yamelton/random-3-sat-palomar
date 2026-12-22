module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint12
import all TrackStair.ZPoint12
public meta import TrackStair.ZPoint12
public import TrackPower.Read12
import all TrackPower.Read12
public meta import TrackPower.Read12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z12" ThreeSat.Window.band12 #[1260,760,500,500,500,240,240,240,240,240,240,240,0,0,0,0] 0 980
