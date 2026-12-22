module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths12
import all TrackStair.ZWidths12
public meta import TrackStair.ZWidths12
public import TrackPower.Point12
import all TrackPower.Point12
public meta import TrackPower.Point12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z12" ThreeSat.Window.band12 #[1260,760,500,500,500,240,240,240,240,240,240,240,0,0,0,0]
