module
public import TrackStair.ZPoint09
import all TrackStair.ZPoint09
public meta import TrackStair.ZPoint09
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z09" ThreeSat.Window.band09 #[1100,660,660,440,220,220,220,220,220,220,0,0,0]

#print axioms TrackStair.WZ09.mix_ok
