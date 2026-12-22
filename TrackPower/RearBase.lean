module
public import TrackPower.Phases
public meta import TrackPower.Phases
public import TrackMidpoint.RearFast
public meta import TrackMidpoint.RearFast
public import TrackMidpoint.RearReady
public meta import TrackMidpoint.RearReady
@[expose] public section


open TrackPower.Signal.Emit
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| raysDef false
run_cmd Lean.Elab.Command.liftCoreM <| paintDef false false
run_cmd Lean.Elab.Command.liftCoreM <| paintDef false true

