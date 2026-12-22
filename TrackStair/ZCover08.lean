module
public import TrackStair.ZC08S0000
import all TrackStair.ZC08S0000
public meta import TrackStair.ZC08S0000
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.combine "Z08" ThreeSat.Window.band08 [(0,860)]

#print axioms TrackStair.WZ08.covered
