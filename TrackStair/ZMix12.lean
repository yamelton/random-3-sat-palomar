module
public import TrackStair.ZPoint12
import all TrackStair.ZPoint12
public meta import TrackStair.ZPoint12
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z12" ThreeSat.Window.band12 #[1260,760,500,500,500,240,240,240,240,240,240,240,0,0,0,0]

#print axioms TrackStair.WZ12.mix_ok
