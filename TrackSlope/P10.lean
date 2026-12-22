module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B10
import all ThreeSat.Windows.B10
public meta import ThreeSat.Windows.B10
public import TrackPower.Point10
import all TrackPower.Point10
public meta import TrackPower.Point10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "10" ThreeSat.Window.band10.r ThreeSat.Window.band10.s

#print axioms TrackSlope.W10.maxQ_cond
#print axioms TrackSlope.W10.bound_cond
