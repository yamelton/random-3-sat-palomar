module
public import TrackStair.ZPoint15
import all TrackStair.ZPoint15
public meta import TrackStair.ZPoint15
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z15" ThreeSat.Window.band15 #[900,600,600,600,600,300,300,300,300,300,300,300,300,300,300,0,0,0,0]

#print axioms TrackStair.WZ15.mix_ok
