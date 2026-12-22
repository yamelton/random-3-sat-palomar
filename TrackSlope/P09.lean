module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B09
import all ThreeSat.Windows.B09
public meta import ThreeSat.Windows.B09
public import TrackPower.Point09
import all TrackPower.Point09
public meta import TrackPower.Point09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "09" ThreeSat.Window.band09.r ThreeSat.Window.band09.s

#print axioms TrackSlope.W09.maxQ_cond
#print axioms TrackSlope.W09.bound_cond
