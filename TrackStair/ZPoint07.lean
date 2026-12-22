module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths07
import all TrackStair.ZWidths07
public meta import TrackStair.ZWidths07
public import TrackPower.Point07
import all TrackPower.Point07
public meta import TrackPower.Point07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z07" ThreeSat.Window.band07 #[1340,440,440,220,220,220,220,220,220,220,0,0,0,0]
