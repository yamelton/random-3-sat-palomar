module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 5
#print axioms TrackBatch.Columns.lineB5
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 6
#print axioms TrackBatch.Columns.lineB6
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 7
#print axioms TrackBatch.Columns.lineB7
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 8
#print axioms TrackBatch.Columns.lineB8
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 9
#print axioms TrackBatch.Columns.lineB9
