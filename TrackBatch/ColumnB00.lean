module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 0
#print axioms TrackBatch.Columns.lineB0
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 1
#print axioms TrackBatch.Columns.lineB1
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 2
#print axioms TrackBatch.Columns.lineB2
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 3
#print axioms TrackBatch.Columns.lineB3
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 4
#print axioms TrackBatch.Columns.lineB4
