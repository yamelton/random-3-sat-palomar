module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint06
import all TrackStair.ZPoint06
public meta import TrackStair.ZPoint06
public import TrackPower.Read06
import all TrackPower.Read06
public meta import TrackPower.Read06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z06" ThreeSat.Window.band06 #[1200,480,480,240,240,240,240,240,240,240,240,0,0,0,0] 0 910
