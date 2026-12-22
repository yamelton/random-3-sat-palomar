module
public import TrackMidpoint.Build
import all TrackMidpoint.Build
public meta import TrackMidpoint.Build
public import SatFront
import all SatFront
public meta import SatFront
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1048576

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Build.part false 30 34
