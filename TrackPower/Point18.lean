module
public import TrackStair.ZWidths18
import all TrackStair.ZWidths18
public meta import TrackStair.ZWidths18
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W18
import all TrackReference.W18
public meta import TrackReference.W18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "18" ThreeSat.Window.band18 TrackPanelStair.cutsZ18
