module
public import TrackStair.ZWidths03
import all TrackStair.ZWidths03
public meta import TrackStair.ZWidths03
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W03
import all TrackReference.W03
public meta import TrackReference.W03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "03" ThreeSat.Window.band03 TrackPanelStair.cutsZ03
