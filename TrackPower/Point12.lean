module
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public meta import TrackSlope.Fragments
public import TrackReference.W12
import all TrackReference.W12
public meta import TrackReference.W12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackSlope.Fragments.points "12" ThreeSat.Window.band12
