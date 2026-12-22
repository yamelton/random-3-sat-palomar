module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B04
import all ThreeSat.Windows.B04
public meta import ThreeSat.Windows.B04
public import TrackPower.Point04
import all TrackPower.Point04
public meta import TrackPower.Point04
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "04" ThreeSat.Window.band04.r ThreeSat.Window.band04.s

#print axioms TrackSlope.W04.maxQ_cond
#print axioms TrackSlope.W04.bound_cond
