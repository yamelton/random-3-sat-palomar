module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths17
import all TrackStair.ZWidths17
public meta import TrackStair.ZWidths17
public import TrackPower.Point17
import all TrackPower.Point17
public meta import TrackPower.Point17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z17" ThreeSat.Window.band17 #[1080,720,540,540,540,360,360,360,180,180,180,180,180,180,180,180,180,180,180,180,0,0,0,0]
