module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths06
import all TrackStair.ZWidths06
public meta import TrackStair.ZWidths06
public import TrackStair.ZPieces06
import all TrackStair.ZPieces06
public meta import TrackStair.ZPieces06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z06" ThreeSat.Window.band06 #[1200,480,480,240,240,240,240,240,240,240,240,0,0,0,0]
