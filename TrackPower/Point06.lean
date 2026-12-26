module
public import TrackStair.ZWidths06
import all TrackStair.ZWidths06
public meta import TrackStair.ZWidths06
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W06
import all TrackReference.W06
public meta import TrackReference.W06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "06" ThreeSat.Window.band06 TrackPanelStair.cutsZ06
