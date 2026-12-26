module
public import TrackStair.ZWidths08
import all TrackStair.ZWidths08
public meta import TrackStair.ZWidths08
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W08
import all TrackReference.W08
public meta import TrackReference.W08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "08" ThreeSat.Window.band08 TrackPanelStair.cutsZ08
