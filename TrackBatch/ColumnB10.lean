module
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public meta import TrackBatch.ColumnGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 10
#print axioms TrackBatch.Columns.lineB10
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 11
#print axioms TrackBatch.Columns.lineB11
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 12
#print axioms TrackBatch.Columns.lineB12
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 13
#print axioms TrackBatch.Columns.lineB13
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Columns.Generation.generate false 14
#print axioms TrackBatch.Columns.lineB14
