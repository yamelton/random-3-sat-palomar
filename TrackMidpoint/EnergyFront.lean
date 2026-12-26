module
public import TrackMidpoint.FrontFast
import all TrackMidpoint.FrontFast
public meta import TrackMidpoint.FrontFast
public import TrackMidpoint.EnergyBuild
import all TrackMidpoint.EnergyBuild
public meta import TrackMidpoint.EnergyBuild
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Energy.Generate.generate false

#print axioms TrackMidpoint.frontBound.ok
