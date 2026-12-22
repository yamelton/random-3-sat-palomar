module
public import TrackMidpoint.Transpose
import all TrackMidpoint.Transpose
public meta import TrackMidpoint.Transpose
public import TrackMidpoint.Prefix
import all TrackMidpoint.Prefix
public meta import TrackMidpoint.Prefix
public import TrackMidpoint.RearPacked
import all TrackMidpoint.RearPacked
public meta import TrackMidpoint.RearPacked
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar TrackBatch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.transpose true

theorem rear_columns : Cols.Correct 91 rearData rearColumns :=
  Cols.correct (xs:=rearPackBlocks) rear_rep (Index.atIndex rearColumns.ok)

#print axioms rearColumns.ok
#print axioms rear_columns
end TrackMidpoint
