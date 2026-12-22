module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B17
import all ThreeSat.Windows.B17
public meta import ThreeSat.Windows.B17
public import TrackPower.Point17
import all TrackPower.Point17
public meta import TrackPower.Point17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "17" ThreeSat.Window.band17.r ThreeSat.Window.band17.s

#print axioms TrackSlope.W17.maxQ_cond
#print axioms TrackSlope.W17.bound_cond
