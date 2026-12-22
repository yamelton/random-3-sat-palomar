module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 9
#print axioms TrackBatch.Columns.lineA9
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 10
#print axioms TrackBatch.Columns.lineA10
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 11
#print axioms TrackBatch.Columns.lineA11
