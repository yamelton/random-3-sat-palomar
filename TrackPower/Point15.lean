module
public import TrackStair.ZWidths15
import all TrackStair.ZWidths15
public meta import TrackStair.ZWidths15
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W15
import all TrackReference.W15
public meta import TrackReference.W15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "15" ThreeSat.Window.band15 TrackPanelStair.cutsZ15
