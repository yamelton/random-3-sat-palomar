module
public import TrackStair.ZPoint11
import all TrackStair.ZPoint11
public meta import TrackStair.ZPoint11
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z11" ThreeSat.Window.band11 #[1160,700,460,460,220,220,220,220,220,220,220,0,0,0]

#print axioms TrackStair.WZ11.mix_ok
