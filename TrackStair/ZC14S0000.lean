module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint14
import all TrackStair.ZPoint14
public meta import TrackStair.ZPoint14
public import TrackPower.Read14
import all TrackPower.Read14
public meta import TrackPower.Read14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z14" ThreeSat.Window.band14 #[1160,860,580,580,580,280,280,280,280,280,280,280,280,280,0,0,0,0] 0 1140
