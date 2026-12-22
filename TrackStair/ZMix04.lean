module
public import TrackStair.ZPoint04
import all TrackStair.ZPoint04
public meta import TrackStair.ZPoint04
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z04" ThreeSat.Window.band04 #[1420,560,560,280,280,280,280,280,280,280,280,0,0,0,0,0,0,0]

#print axioms TrackStair.WZ04.mix_ok
