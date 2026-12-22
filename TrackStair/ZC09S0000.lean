module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint09
import all TrackStair.ZPoint09
public meta import TrackStair.ZPoint09
public import TrackPower.Read09
import all TrackPower.Read09
public meta import TrackPower.Read09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z09" ThreeSat.Window.band09 #[1100,660,660,440,220,220,220,220,220,220,0,0,0] 0 830
