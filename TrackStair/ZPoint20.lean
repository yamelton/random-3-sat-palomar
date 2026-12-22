module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths20
import all TrackStair.ZWidths20
public meta import TrackStair.ZWidths20
public import TrackPower.Point20
import all TrackPower.Point20
public meta import TrackPower.Point20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z20" ThreeSat.Window.band20 #[1280,1020,760,760,500,500,500,500,500,240,240,240,240,240,240,240,240,240,240,240,240,240,240,0,0,0,0,0,0,0,0,0,0,0,0,0]

