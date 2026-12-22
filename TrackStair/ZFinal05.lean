module
public import TrackStair.ZMix05
import all TrackStair.ZMix05
public meta import TrackStair.ZMix05
public import TrackSlope.FinalBuild
import all TrackSlope.FinalBuild
public meta import TrackSlope.FinalBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Final.Build.build `TrackStair.WZ05 ThreeSat.Window.band05.r (Lean.mkApp (Lean.mkConst ``ThreeSat.Cascade.Band.r) (TrackPower.Window.Gen.axis "05"))

#print axioms TrackStair.WZ05.final_ok
