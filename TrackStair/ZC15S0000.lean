module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint15
import all TrackStair.ZPoint15
public meta import TrackStair.ZPoint15
public import TrackPower.Read15
import all TrackPower.Read15
public meta import TrackPower.Read15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z15" ThreeSat.Window.band15 #[900,600,600,600,600,300,300,300,300,300,300,300,300,300,300,0,0,0,0] 0 1200
