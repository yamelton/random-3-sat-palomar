module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B19
import all ThreeSat.Windows.B19
public meta import ThreeSat.Windows.B19
public import TrackPower.Point19
import all TrackPower.Point19
public meta import TrackPower.Point19
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "19" ThreeSat.Window.band19.r ThreeSat.Window.band19.s

#print axioms TrackSlope.W19.maxQ_cond
#print axioms TrackSlope.W19.bound_cond
