module
public import TrackMidpoint.Front00
import all TrackMidpoint.Front00
public meta import TrackMidpoint.Front00
public import TrackMidpoint.Front06
import all TrackMidpoint.Front06
public meta import TrackMidpoint.Front06
public import TrackMidpoint.Front12
import all TrackMidpoint.Front12
public meta import TrackMidpoint.Front12
public import TrackMidpoint.Front18
import all TrackMidpoint.Front18
public meta import TrackMidpoint.Front18
public import TrackMidpoint.Front24
import all TrackMidpoint.Front24
public meta import TrackMidpoint.Front24
public import TrackMidpoint.Front30
import all TrackMidpoint.Front30
public meta import TrackMidpoint.Front30
public import TrackMidpoint.Merge
import all TrackMidpoint.Merge
public meta import TrackMidpoint.Merge
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM <| TrackMidpoint.Build.finish false

#print axioms TrackMidpoint.front_eq
#print axioms TrackMidpoint.front_valid
