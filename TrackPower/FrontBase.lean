module
public import TrackPower.Phases
import all TrackPower.Phases
public meta import TrackPower.Phases
public import TrackMidpoint.EnergyFront
import all TrackMidpoint.EnergyFront
public meta import TrackMidpoint.EnergyFront
public import TrackMidpoint.FrontFast
import all TrackMidpoint.FrontFast
public meta import TrackMidpoint.FrontFast
public import TrackMidpoint.FrontReady
import all TrackMidpoint.FrontReady
public meta import TrackMidpoint.FrontReady
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| raysDef true
run_cmd Lean.Elab.Command.liftCoreM <| paintDef true false
run_cmd Lean.Elab.Command.liftCoreM <| paintDef true true

