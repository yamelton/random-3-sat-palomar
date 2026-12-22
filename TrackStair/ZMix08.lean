module
public import TrackStair.ZPoint08
import all TrackStair.ZPoint08
public meta import TrackStair.ZPoint08
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z08" ThreeSat.Window.band08 #[1380,680,460,220,220,220,220,220,220,220,220,0,0,0]

#print axioms TrackStair.WZ08.mix_ok
