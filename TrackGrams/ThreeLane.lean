module
public import TrackGrams.LaneSparse
import all TrackGrams.LaneSparse
public meta import TrackGrams.LaneSparse
public import TrackGrams.Measured
import all TrackGrams.Measured
public meta import TrackGrams.Measured
public import TrackGrams.ThreePacks
import all TrackGrams.ThreePacks
public meta import TrackGrams.ThreePacks
public import TrackGrams.LaneColumns
import all TrackGrams.LaneColumns
public meta import TrackGrams.LaneColumns
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
open TrackGrams

run_cmd Lean.Elab.Command.liftCoreM <| Lane.Sparse.all Build.three
#print axioms TrackGrams.ThreeEntries.Packed.valid
