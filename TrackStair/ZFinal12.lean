module
public import TrackStair.ZMix12
import all TrackStair.ZMix12
public meta import TrackStair.ZMix12
public import TrackSlope.FinalBuild
import all TrackSlope.FinalBuild
public meta import TrackSlope.FinalBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Final.Build.build `TrackStair.WZ12 ThreeSat.Window.band12.r (Lean.mkApp (Lean.mkConst ``ThreeSat.Cascade.Band.r) (TrackPower.Window.Gen.axis "12"))

#print axioms TrackStair.WZ12.final_ok
