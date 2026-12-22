module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint20
import all TrackStair.ZPoint20
public meta import TrackStair.ZPoint20
public import TrackPower.Read20
import all TrackPower.Read20
public meta import TrackPower.Read20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z20" ThreeSat.Window.band20 #[1280,1020,760,760,500,500,500,500,500,240,240,240,240,240,240,240,240,240,240,240,240,240,240,0,0,0,0,0,0,0,0,0,0,0,0,0] 0 2280

