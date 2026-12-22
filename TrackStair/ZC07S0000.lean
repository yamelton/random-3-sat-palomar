module
public import TrackStair.Rows
import all TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint07
import all TrackStair.ZPoint07
public meta import TrackStair.ZPoint07
public import TrackPower.Read07
import all TrackPower.Read07
public meta import TrackPower.Read07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z07" ThreeSat.Window.band07 #[1340,440,440,220,220,220,220,220,220,220,0,0,0,0] 0 840
