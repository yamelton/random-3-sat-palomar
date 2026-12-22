module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 15
#print axioms TrackBatch.Columns.lineA15
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 16
#print axioms TrackBatch.Columns.lineA16
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate true 17
#print axioms TrackBatch.Columns.lineA17
