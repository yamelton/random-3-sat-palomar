module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B03
import all ThreeSat.Windows.B03
public meta import ThreeSat.Windows.B03
public import TrackPower.Point03
import all TrackPower.Point03
public meta import TrackPower.Point03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "03" ThreeSat.Window.band03.r ThreeSat.Window.band03.s

#print axioms TrackSlope.W03.maxQ_cond
#print axioms TrackSlope.W03.bound_cond
