module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths05
import all TrackStair.ZWidths05
public meta import TrackStair.ZWidths05
public import TrackPower.Point05
import all TrackPower.Point05
public meta import TrackPower.Point05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z05" ThreeSat.Window.band05 #[1260,500,500,240,240,240,240,240,240,240,240,0,0,0,0,0]
