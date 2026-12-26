module
public import TrackPower.Phases
import all TrackPower.Phases
public meta import TrackPower.Phases
public import TrackMidpoint.EnergyRear
import all TrackMidpoint.EnergyRear
public meta import TrackMidpoint.EnergyRear
public import TrackMidpoint.RearFast
import all TrackMidpoint.RearFast
public meta import TrackMidpoint.RearFast
public import TrackMidpoint.RearReady
import all TrackMidpoint.RearReady
public meta import TrackMidpoint.RearReady
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| raysDef false
run_cmd Lean.Elab.Command.liftCoreM <| paintDef false false
run_cmd Lean.Elab.Command.liftCoreM <| paintDef false true

