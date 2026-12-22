module
public import TrackStair.ZPoint13
import all TrackStair.ZPoint13
public meta import TrackStair.ZPoint13
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z13" ThreeSat.Window.band13 #[1060,780,520,520,520,260,260,260,260,260,260,260,260,0,0,0,0]

#print axioms TrackStair.WZ13.mix_ok
