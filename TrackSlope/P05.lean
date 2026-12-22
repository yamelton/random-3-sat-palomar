module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B05
import all ThreeSat.Windows.B05
public meta import ThreeSat.Windows.B05
public import TrackPower.Point05
import all TrackPower.Point05
public meta import TrackPower.Point05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "05" ThreeSat.Window.band05.r ThreeSat.Window.band05.s

#print axioms TrackSlope.W05.maxQ_cond
#print axioms TrackSlope.W05.bound_cond
