module
public import TrackStair.ZPoint20
import all TrackStair.ZPoint20
public meta import TrackStair.ZPoint20
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z20" ThreeSat.Window.band20 #[1280,1020,760,760,500,500,500,500,500,240,240,240,240,240,240,240,240,240,240,240,240,240,240,0,0,0,0,0,0,0,0,0,0,0,0,0]

#print axioms TrackStair.WZ20.mix_ok

