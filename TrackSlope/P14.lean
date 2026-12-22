module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B14
import all ThreeSat.Windows.B14
public meta import ThreeSat.Windows.B14
public import TrackPower.Point14
import all TrackPower.Point14
public meta import TrackPower.Point14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "14" ThreeSat.Window.band14.r ThreeSat.Window.band14.s

#print axioms TrackSlope.W14.maxQ_cond
#print axioms TrackSlope.W14.bound_cond
