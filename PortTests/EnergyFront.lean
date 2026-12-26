module
public import TrackMidpoint.FrontFast
import all TrackMidpoint.FrontFast
public meta import TrackMidpoint.FrontFast
public import PortTests.EnergyBlock
import all PortTests.EnergyBlock
public meta import PortTests.EnergyBlock
@[expose] public section

/-! A complete matrix certificate for one block of 100 real source rows. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <|
  PortTests.EnergyBlock.installBlock false 32 `PortTests.EnergyFront.sample

#print axioms PortTests.EnergyFront.sample.ok
