module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths18
import all TrackStair.ZWidths18
public meta import TrackStair.ZWidths18
public import TrackPower.Point18
import all TrackPower.Point18
public meta import TrackPower.Point18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z18" ThreeSat.Window.band18 #[1200,800,600,600,400,400,400,400,400,200,200,200,200,200,200,200,200,200,200,200,200,200,0,0,0,0,0,0]
