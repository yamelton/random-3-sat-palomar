module
public import TrackBatch.ColumnTablesA
import all TrackBatch.ColumnTablesA
public meta import TrackBatch.ColumnTablesA
public import TrackBatch.WideGenerator
import all TrackBatch.WideGenerator
public meta import TrackBatch.WideGenerator
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM <| TrackBatch.Wide.Generation.makeGrid true false
#print axioms TrackBatch.Wide.gridA0.ok
