module
public import TrackStair.ZPoint19
import all TrackStair.ZPoint19
public meta import TrackStair.ZPoint19
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z19" ThreeSat.Window.band19 #[1140,920,680,680,680,460,460,460,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,0,0,0,0,0,0,0,0]

#print axioms TrackStair.WZ19.mix_ok
