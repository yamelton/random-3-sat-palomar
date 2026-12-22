module
public import TrackMidpoint.Low03Tiles
import all TrackMidpoint.Low03Tiles
public meta import TrackMidpoint.Low03Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W03
import all TrackReference.W03
public meta import TrackReference.W03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W03.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W03
    (Lean.mkConst `TrackReference.W03.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W03
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W03 985000 690723 U W

#print axioms TrackMidpoint.Low.W03.factors.ok
#print axioms TrackMidpoint.Low.W03.rows.ok
