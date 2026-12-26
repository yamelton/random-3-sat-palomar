module
public import TrackPower.RearBase
import all TrackPower.RearBase
public meta import TrackPower.RearBase
public import PortTests.EnergyTrial
import all PortTests.EnergyTrial
public meta import PortTests.EnergyTrial
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 220
run_cmd Lean.Elab.Command.liftCoreM <|
  PortTests.EnergyTrial.compare false [0,780,1500,2400,3183]

run_cmd Lean.Elab.Command.liftCoreM <| PortTests.EnergyTrial.boundaries false

#print axioms TrackPower.Rear.sample3183
#print axioms TrackPower.Right.sample3183
#print axioms TrackPower.Rear.trial.hi
#print axioms TrackPower.Right.trial.hi
