module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths19
import all TrackStair.ZWidths19
public meta import TrackStair.ZWidths19
public import TrackPower.Point19
import all TrackPower.Point19
public meta import TrackPower.Point19
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z19" ThreeSat.Window.band19 #[1140,920,680,680,680,460,460,460,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,0,0,0,0,0,0,0,0]
