module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint08
import all TrackStair.ZPoint08
public meta import TrackStair.ZPoint08
public import TrackPower.Read08
import all TrackPower.Read08
public meta import TrackPower.Read08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z08" ThreeSat.Window.band08 #[1380,680,460,220,220,220,220,220,220,220,220,0,0,0] 0 860
