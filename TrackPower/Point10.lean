module
public import TrackStair.ZWidths10
import all TrackStair.ZWidths10
public meta import TrackStair.ZWidths10
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W10
import all TrackReference.W10
public meta import TrackReference.W10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "10" ThreeSat.Window.band10 TrackPanelStair.cutsZ10
