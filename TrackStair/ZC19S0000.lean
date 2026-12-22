module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint19
import all TrackStair.ZPoint19
public meta import TrackStair.ZPoint19
public import TrackPower.Read19
import all TrackPower.Read19
public meta import TrackPower.Read19
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z19" ThreeSat.Window.band19 #[1140,920,680,680,680,460,460,460,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,0,0,0,0,0,0,0,0] 0 2000
