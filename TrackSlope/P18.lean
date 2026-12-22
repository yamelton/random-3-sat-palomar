module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B18
import all ThreeSat.Windows.B18
public meta import ThreeSat.Windows.B18
public import TrackPower.Point18
import all TrackPower.Point18
public meta import TrackPower.Point18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "18" ThreeSat.Window.band18.r ThreeSat.Window.band18.s

#print axioms TrackSlope.W18.maxQ_cond
#print axioms TrackSlope.W18.bound_cond
