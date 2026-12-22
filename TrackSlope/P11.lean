module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B11
import all ThreeSat.Windows.B11
public meta import ThreeSat.Windows.B11
public import TrackPower.Point11
import all TrackPower.Point11
public meta import TrackPower.Point11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "11" ThreeSat.Window.band11.r ThreeSat.Window.band11.s

#print axioms TrackSlope.W11.maxQ_cond
#print axioms TrackSlope.W11.bound_cond
