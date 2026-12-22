module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths10
import all TrackStair.ZWidths10
public meta import TrackStair.ZWidths10
public import TrackPower.Point10
import all TrackPower.Point10
public meta import TrackPower.Point10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z10" ThreeSat.Window.band10 #[1120,660,660,440,220,220,220,220,220,220,0,0,0,0]
