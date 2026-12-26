module
public import TrackStair.ZWidths05
import all TrackStair.ZWidths05
public meta import TrackStair.ZWidths05
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W05
import all TrackReference.W05
public meta import TrackReference.W05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "05" ThreeSat.Window.band05 TrackPanelStair.cutsZ05
