module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B12
import all ThreeSat.Windows.B12
public meta import ThreeSat.Windows.B12
public import TrackPower.Point12
import all TrackPower.Point12
public meta import TrackPower.Point12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "12" ThreeSat.Window.band12.r ThreeSat.Window.band12.s

#print axioms TrackSlope.W12.maxQ_cond
#print axioms TrackSlope.W12.bound_cond
