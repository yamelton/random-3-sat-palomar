module
public import TrackStair.ZPoint03
import all TrackStair.ZPoint03
public meta import TrackStair.ZPoint03
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z03" ThreeSat.Window.band03 #[1460,640,480,320,320,320,160,160,160,160,160,160,160,0,0,0,0,0,0,0,0]

#print axioms TrackStair.WZ03.mix_ok
