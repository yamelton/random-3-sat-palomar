module
public import TrackStair.ZC10S0000
import all TrackStair.ZC10S0000
public meta import TrackStair.ZC10S0000
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.combine "Z10" ThreeSat.Window.band10 [(0,850)]

#print axioms TrackStair.WZ10.covered
