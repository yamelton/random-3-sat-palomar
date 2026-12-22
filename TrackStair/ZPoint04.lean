module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths04
import all TrackStair.ZWidths04
public meta import TrackStair.ZWidths04
public import TrackPower.Point04
import all TrackPower.Point04
public meta import TrackPower.Point04
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z04" ThreeSat.Window.band04 #[1420,560,560,280,280,280,280,280,280,280,280,0,0,0,0,0,0,0]

