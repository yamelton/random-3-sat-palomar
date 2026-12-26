module
public import TrackStair.ZWidths14
import all TrackStair.ZWidths14
public meta import TrackStair.ZWidths14
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W14
import all TrackReference.W14
public meta import TrackReference.W14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "14" ThreeSat.Window.band14 TrackPanelStair.cutsZ14
