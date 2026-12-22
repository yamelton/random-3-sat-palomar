module
public import TrackMidpoint.Build
public meta import TrackMidpoint.Build
public import SatRear
public meta import SatRear
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Build.part true 50 56
