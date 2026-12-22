module
public import TrackStair.ZPoint07
import all TrackStair.ZPoint07
public meta import TrackStair.ZPoint07
public import TrackStair.MixBuild
import all TrackStair.MixBuild
public meta import TrackStair.MixBuild
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.buildMix "Z07" ThreeSat.Window.band07 #[1340,440,440,220,220,220,220,220,220,220,0,0,0,0]

#print axioms TrackStair.WZ07.mix_ok
