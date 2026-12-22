module
public import TrackMidpoint.Rear00
import all TrackMidpoint.Rear00
public meta import TrackMidpoint.Rear00
public import TrackMidpoint.Rear10
import all TrackMidpoint.Rear10
public meta import TrackMidpoint.Rear10
public import TrackMidpoint.Rear20
import all TrackMidpoint.Rear20
public meta import TrackMidpoint.Rear20
public import TrackMidpoint.Rear30
import all TrackMidpoint.Rear30
public meta import TrackMidpoint.Rear30
public import TrackMidpoint.Rear40
import all TrackMidpoint.Rear40
public meta import TrackMidpoint.Rear40
public import TrackMidpoint.Rear50
import all TrackMidpoint.Rear50
public meta import TrackMidpoint.Rear50
public import TrackMidpoint.Merge
import all TrackMidpoint.Merge
public meta import TrackMidpoint.Merge
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Build.finish true

#print axioms TrackMidpoint.rear_eq
#print axioms TrackMidpoint.rear_valid
