module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B15
import all ThreeSat.Windows.B15
public meta import ThreeSat.Windows.B15
public import TrackPower.Point15
import all TrackPower.Point15
public meta import TrackPower.Point15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "15" ThreeSat.Window.band15.r ThreeSat.Window.band15.s

#print axioms TrackSlope.W15.maxQ_cond
#print axioms TrackSlope.W15.bound_cond
