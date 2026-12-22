module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint18
import all TrackStair.ZPoint18
public meta import TrackStair.ZPoint18
public import TrackPower.Read18
import all TrackPower.Read18
public meta import TrackPower.Read18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z18" ThreeSat.Window.band18 #[1200,800,600,600,400,400,400,400,400,200,200,200,200,200,200,200,200,200,200,200,200,200,0,0,0,0,0,0] 0 1730
