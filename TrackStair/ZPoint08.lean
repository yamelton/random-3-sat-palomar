module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths08
import all TrackStair.ZWidths08
public meta import TrackStair.ZWidths08
public import TrackPower.Point08
import all TrackPower.Point08
public meta import TrackPower.Point08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z08" ThreeSat.Window.band08 #[1380,680,460,220,220,220,220,220,220,220,220,0,0,0]
