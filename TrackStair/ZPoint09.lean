module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths09
import all TrackStair.ZWidths09
public meta import TrackStair.ZWidths09
public import TrackStair.ZPieces09
import all TrackStair.ZPieces09
public meta import TrackStair.ZPieces09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z09" ThreeSat.Window.band09 #[1100,660,660,440,220,220,220,220,220,220,0,0,0]
