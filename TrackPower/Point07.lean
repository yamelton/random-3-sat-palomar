module
public import TrackStair.ZWidths07
import all TrackStair.ZWidths07
public meta import TrackStair.ZWidths07
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W07
import all TrackReference.W07
public meta import TrackReference.W07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "07" ThreeSat.Window.band07 TrackPanelStair.cutsZ07
