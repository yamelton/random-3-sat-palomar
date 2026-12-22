module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths03
import all TrackStair.ZWidths03
public meta import TrackStair.ZWidths03
public import TrackStair.ZPieces03
import all TrackStair.ZPieces03
public meta import TrackStair.ZPieces03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z03" ThreeSat.Window.band03 #[1460,640,480,320,320,320,160,160,160,160,160,160,160,0,0,0,0,0,0,0,0]
