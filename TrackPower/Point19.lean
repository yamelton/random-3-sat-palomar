module
public import TrackStair.ZWidths19
import all TrackStair.ZWidths19
public meta import TrackStair.ZWidths19
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W19
import all TrackReference.W19
public meta import TrackReference.W19
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.stairPoints "19" ThreeSat.Window.band19 TrackPanelStair.cutsZ19
