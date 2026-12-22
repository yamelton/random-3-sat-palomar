module
public import TrackMidpoint.Low17Tiles
import all TrackMidpoint.Low17Tiles
public meta import TrackMidpoint.Low17Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W17
import all TrackReference.W17
public meta import TrackReference.W17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W17.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W17
    (Lean.mkConst `TrackReference.W17.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W17
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W17 940000 1513567 U W

#print axioms TrackMidpoint.Low.W17.factors.ok
#print axioms TrackMidpoint.Low.W17.rows.ok
