module
public import TrackStair.ZWidths09
import all TrackStair.ZWidths09
public meta import TrackStair.ZWidths09
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W09
import all TrackReference.W09
public meta import TrackReference.W09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "09" ThreeSat.Window.band09 TrackPanelStair.cutsZ09
