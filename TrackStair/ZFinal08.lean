module
public import TrackStair.ZMix08
import all TrackStair.ZMix08
public meta import TrackStair.ZMix08
public import TrackSlope.FinalBuild
import all TrackSlope.FinalBuild
public meta import TrackSlope.FinalBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Final.Build.build `TrackStair.WZ08 ThreeSat.Window.band08.r (Lean.mkApp (Lean.mkConst ``ThreeSat.Cascade.Band.r) (TrackPower.Window.Gen.axis "08"))

#print axioms TrackStair.WZ08.final_ok
