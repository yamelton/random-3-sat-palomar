module
public import TrackStair.ZPoint10
import all TrackStair.ZPoint10
public meta import TrackStair.ZPoint10
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z10" ThreeSat.Window.band10 #[1120,660,660,440,220,220,220,220,220,220,0,0,0,0]

#print axioms TrackStair.WZ10.mix_ok
