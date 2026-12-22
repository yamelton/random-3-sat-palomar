module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B06
import all ThreeSat.Windows.B06
public meta import ThreeSat.Windows.B06
public import TrackPower.Point06
import all TrackPower.Point06
public meta import TrackPower.Point06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "06" ThreeSat.Window.band06.r ThreeSat.Window.band06.s

#print axioms TrackSlope.W06.maxQ_cond
#print axioms TrackSlope.W06.bound_cond
