module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint13
import all TrackStair.ZPoint13
public meta import TrackStair.ZPoint13
public import TrackPower.Read13
import all TrackPower.Read13
public meta import TrackPower.Read13
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z13" ThreeSat.Window.band13 #[1060,780,520,520,520,260,260,260,260,260,260,260,260,0,0,0,0] 0 1030
