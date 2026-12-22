module
public import TrackSlope.MaxQBuild
import all TrackSlope.MaxQBuild
public meta import TrackSlope.MaxQBuild
public import ThreeSat.Windows.B07
import all ThreeSat.Windows.B07
public meta import ThreeSat.Windows.B07
public import TrackPower.Point07
import all TrackPower.Point07
public meta import TrackPower.Point07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.MaxQ.point "07" ThreeSat.Window.band07.r ThreeSat.Window.band07.s

#print axioms TrackSlope.W07.maxQ_cond
#print axioms TrackSlope.W07.bound_cond
