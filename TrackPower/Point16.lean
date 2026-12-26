module
public import TrackStair.ZWidths16
import all TrackStair.ZWidths16
public meta import TrackStair.ZWidths16
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W16
import all TrackReference.W16
public meta import TrackReference.W16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "16" ThreeSat.Window.band16 TrackPanelStair.cutsZ16
