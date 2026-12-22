module
public import TrackStair.ZPoint16
import all TrackStair.ZPoint16
public meta import TrackStair.ZPoint16
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z16" ThreeSat.Window.band16 #[1180,840,680,500,500,500,340,340,340,160,160,160,160,160,160,160,160,160,160,0,0,0]

#print axioms TrackStair.WZ16.mix_ok
