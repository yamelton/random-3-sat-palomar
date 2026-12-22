module
public import TrackStair.Proposals
import all TrackStair.Proposals
public meta import TrackStair.Proposals
public import TrackStair.ZWidths13
import all TrackStair.ZWidths13
public meta import TrackStair.ZWidths13
public import TrackPower.Point13
import all TrackPower.Point13
public meta import TrackPower.Point13
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.proposals "Z13" ThreeSat.Window.band13 #[1060,780,520,520,520,260,260,260,260,260,260,260,260,0,0,0,0]
