module
public import TrackMidpoint.LowFactors
import all TrackMidpoint.LowFactors
public meta import TrackMidpoint.LowFactors
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM TrackMidpoint.Low.Shared.setup
