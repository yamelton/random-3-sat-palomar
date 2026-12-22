module
public import TrackStair.ZPoint05
import all TrackStair.ZPoint05
public meta import TrackStair.ZPoint05
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z05" ThreeSat.Window.band05 #[1260,500,500,240,240,240,240,240,240,240,240,0,0,0,0,0]

#print axioms TrackStair.WZ05.mix_ok
