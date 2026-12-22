module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 6
#print axioms TrackBatch.Columns.lineA6
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 7
#print axioms TrackBatch.Columns.lineA7
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 8
#print axioms TrackBatch.Columns.lineA8
