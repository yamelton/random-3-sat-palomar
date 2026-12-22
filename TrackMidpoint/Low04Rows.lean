module
public import TrackMidpoint.Low04Tiles
import all TrackMidpoint.Low04Tiles
public meta import TrackMidpoint.Low04Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W04
import all TrackReference.W04
public meta import TrackReference.W04
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W04.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W04
    (Lean.mkConst `TrackReference.W04.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W04
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W04 985000 694975 U W

#print axioms TrackMidpoint.Low.W04.factors.ok
#print axioms TrackMidpoint.Low.W04.rows.ok
