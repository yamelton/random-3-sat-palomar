module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths15
import all TrackStair.ZWidths15
public meta import TrackStair.ZWidths15
public import TrackPower.Point15
import all TrackPower.Point15
public meta import TrackPower.Point15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z15" ThreeSat.Window.band15 #[900,600,600,600,600,300,300,300,300,300,300,300,300,300,300,0,0,0,0]
