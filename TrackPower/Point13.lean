module
public import TrackStair.ZWidths13
import all TrackStair.ZWidths13
public meta import TrackStair.ZWidths13
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W13
import all TrackReference.W13
public meta import TrackReference.W13
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "13" ThreeSat.Window.band13 TrackPanelStair.cutsZ13
