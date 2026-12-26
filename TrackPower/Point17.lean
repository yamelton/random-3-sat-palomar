module
public import TrackStair.ZWidths17
import all TrackStair.ZWidths17
public meta import TrackStair.ZWidths17
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W17
import all TrackReference.W17
public meta import TrackReference.W17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "17" ThreeSat.Window.band17 TrackPanelStair.cutsZ17
