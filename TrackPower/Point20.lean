module
public import TrackStair.ZWidths20
import all TrackStair.ZWidths20
public meta import TrackStair.ZWidths20
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W20
import all TrackReference.W20
public meta import TrackReference.W20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "20" ThreeSat.Window.band20 TrackPanelStair.cutsZ20
