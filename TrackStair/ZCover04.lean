module
public import TrackStair.ZC04S0000
import all TrackStair.ZC04S0000
public meta import TrackStair.ZC04S0000
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackStair.Build.combine "Z04" ThreeSat.Window.band04 [(0,1130)]

#print axioms TrackStair.WZ04.covered
