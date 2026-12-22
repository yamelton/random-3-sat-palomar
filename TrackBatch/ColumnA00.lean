module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 0
#print axioms TrackBatch.Columns.lineA0
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 1
#print axioms TrackBatch.Columns.lineA1
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 2
#print axioms TrackBatch.Columns.lineA2
