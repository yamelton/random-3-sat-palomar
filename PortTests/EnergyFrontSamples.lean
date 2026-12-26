module
public import TrackPower.FrontBase
import all TrackPower.FrontBase
public meta import TrackPower.FrontBase
public import PortTests.EnergyTrial
import all PortTests.EnergyTrial
public meta import PortTests.EnergyTrial
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 220
run_cmd Lean.Elab.Command.liftCoreM <|
  PortTests.EnergyTrial.compare true [0,1360,3200,5030,6783]

#print axioms TrackPower.Front.sample6783
