module
public import TrackMidpoint.Transpose
import all TrackMidpoint.Transpose
public meta import TrackMidpoint.Transpose
public import TrackMidpoint.Prefix
import all TrackMidpoint.Prefix
public meta import TrackMidpoint.Prefix
public import TrackMidpoint.FrontPacked
import all TrackMidpoint.FrontPacked
public meta import TrackMidpoint.FrontPacked
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar TrackBatch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM <| Build.transpose false

theorem front_columns : Cols.Correct 166 frontData frontColumns :=
  Cols.correct (xs:=frontPackBlocks) front_rep (Index.atIndex frontColumns.ok)

#print axioms frontColumns.ok
#print axioms front_columns
end TrackMidpoint
