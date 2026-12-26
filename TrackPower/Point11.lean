module
public import TrackStair.ZWidths11
import all TrackStair.ZWidths11
public meta import TrackStair.ZWidths11
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W11
import all TrackReference.W11
public meta import TrackReference.W11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "11" ThreeSat.Window.band11 TrackPanelStair.cutsZ11
