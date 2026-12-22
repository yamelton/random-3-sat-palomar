module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths11
import all TrackStair.ZWidths11
public meta import TrackStair.ZWidths11
public import TrackPower.Point11
import all TrackPower.Point11
public meta import TrackPower.Point11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z11" ThreeSat.Window.band11 #[1160,700,460,460,220,220,220,220,220,220,220,0,0,0]
