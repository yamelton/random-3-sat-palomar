module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths14
import all TrackStair.ZWidths14
public meta import TrackStair.ZWidths14
public import TrackPower.Point14
import all TrackPower.Point14
public meta import TrackPower.Point14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z14" ThreeSat.Window.band14 #[1160,860,580,580,580,280,280,280,280,280,280,280,280,280,0,0,0,0]
