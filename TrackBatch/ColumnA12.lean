module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 12
#print axioms TrackBatch.Columns.lineA12
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 13
#print axioms TrackBatch.Columns.lineA13
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 14
#print axioms TrackBatch.Columns.lineA14
