module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B20
import all ThreeSat.Windows.B20
public meta import ThreeSat.Windows.B20
public import TrackPower.Point20
import all TrackPower.Point20
public meta import TrackPower.Point20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "20" ThreeSat.Window.band20.r ThreeSat.Window.band20.s

#print axioms TrackSlope.W20.maxQ_cond
#print axioms TrackSlope.W20.bound_cond
