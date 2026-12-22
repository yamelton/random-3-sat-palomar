module
public import TrackStair.ZPoint14
import all TrackStair.ZPoint14
public meta import TrackStair.ZPoint14
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z14" ThreeSat.Window.band14 #[1160,860,580,580,580,280,280,280,280,280,280,280,280,280,0,0,0,0]

#print axioms TrackStair.WZ14.mix_ok
