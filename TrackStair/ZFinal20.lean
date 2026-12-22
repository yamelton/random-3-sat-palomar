module
public import TrackStair.ZMix20
import all TrackStair.ZMix20
public meta import TrackStair.ZMix20
public import TrackSlope.FinalBuild
import all TrackSlope.FinalBuild
public meta import TrackSlope.FinalBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Final.Build.build `TrackStair.WZ20 ThreeSat.Window.band20.r (Lean.mkApp (Lean.mkConst ``ThreeSat.Cascade.Band.r) (TrackPower.Window.Gen.axis "20"))

#print axioms TrackStair.WZ20.final_ok

