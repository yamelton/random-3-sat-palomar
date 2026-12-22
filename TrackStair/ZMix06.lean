module
public import TrackStair.ZPoint06
import all TrackStair.ZPoint06
public meta import TrackStair.ZPoint06
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z06" ThreeSat.Window.band06 #[1200,480,480,240,240,240,240,240,240,240,240,0,0,0,0]

#print axioms TrackStair.WZ06.mix_ok
