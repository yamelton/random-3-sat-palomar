module
public import TrackMidpoint.Low05Tiles
import all TrackMidpoint.Low05Tiles
public meta import TrackMidpoint.Low05Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W05
import all TrackReference.W05
public meta import TrackReference.W05
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W05.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W05
    (Lean.mkConst `TrackReference.W05.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W05
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W05 985000 700069 U W

#print axioms TrackMidpoint.Low.W05.factors.ok
#print axioms TrackMidpoint.Low.W05.rows.ok
