module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 18
#print axioms TrackBatch.Columns.lineA18
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 19
#print axioms TrackBatch.Columns.lineA19
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 20
#print axioms TrackBatch.Columns.lineA20
