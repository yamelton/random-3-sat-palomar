module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B16
import all ThreeSat.Windows.B16
public meta import ThreeSat.Windows.B16
public import TrackPower.Point16
import all TrackPower.Point16
public meta import TrackPower.Point16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "16" ThreeSat.Window.band16.r ThreeSat.Window.band16.s

#print axioms TrackSlope.W16.maxQ_cond
#print axioms TrackSlope.W16.bound_cond
