module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B08
import all ThreeSat.Windows.B08
public meta import ThreeSat.Windows.B08
public import TrackPower.Point08
import all TrackPower.Point08
public meta import TrackPower.Point08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "08" ThreeSat.Window.band08.r ThreeSat.Window.band08.s

#print axioms TrackSlope.W08.maxQ_cond
#print axioms TrackSlope.W08.bound_cond
