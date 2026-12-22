module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint11
import all TrackStair.ZPoint11
public meta import TrackStair.ZPoint11
public import TrackPower.Read11
import all TrackPower.Read11
public meta import TrackPower.Read11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z11" ThreeSat.Window.band11 #[1160,700,460,460,220,220,220,220,220,220,220,0,0,0] 0 880
