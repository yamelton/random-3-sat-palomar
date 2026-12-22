module
public import TrackStair.ZC03S0000
import all TrackStair.ZC03S0000
public meta import TrackStair.ZC03S0000
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.combine "Z03" ThreeSat.Window.band03 [(0,1320)]

#print axioms TrackStair.WZ03.covered
