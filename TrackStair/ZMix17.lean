module
public import TrackStair.ZPoint17
import all TrackStair.ZPoint17
public meta import TrackStair.ZPoint17
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z17" ThreeSat.Window.band17 #[1080,720,540,540,540,360,360,360,180,180,180,180,180,180,180,180,180,180,180,180,0,0,0,0]

#print axioms TrackStair.WZ17.mix_ok
