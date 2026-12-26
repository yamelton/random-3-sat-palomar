module
public import TrackMidpoint.RearFast
import all TrackMidpoint.RearFast
public meta import TrackMidpoint.RearFast
public import TrackMidpoint.EnergyBuild
import all TrackMidpoint.EnergyBuild
public meta import TrackMidpoint.EnergyBuild
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Energy.Generate.generate true

#print axioms TrackMidpoint.rearBound.ok
