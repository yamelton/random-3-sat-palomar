module
public import TrackBatch.ColumnTablesB
import all TrackBatch.ColumnTablesB
public meta import TrackBatch.ColumnTablesB
public import TrackBatch.WideGenerator
import all TrackBatch.WideGenerator
public meta import TrackBatch.WideGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Wide.Generation.makeGrid false false
#print axioms TrackBatch.Wide.gridB0.ok
