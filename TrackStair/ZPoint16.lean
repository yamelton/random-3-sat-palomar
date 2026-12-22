module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths16
import all TrackStair.ZWidths16
public meta import TrackStair.ZWidths16
public import TrackPower.Point16
import all TrackPower.Point16
public meta import TrackPower.Point16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z16" ThreeSat.Window.band16 #[1180,840,680,500,500,500,340,340,340,160,160,160,160,160,160,160,160,160,160,0,0,0]
