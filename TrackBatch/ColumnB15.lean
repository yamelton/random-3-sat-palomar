module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 15
#print axioms TrackBatch.Columns.lineB15
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 16
#print axioms TrackBatch.Columns.lineB16
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 17
#print axioms TrackBatch.Columns.lineB17
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 18
#print axioms TrackBatch.Columns.lineB18
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 19
#print axioms TrackBatch.Columns.lineB19
