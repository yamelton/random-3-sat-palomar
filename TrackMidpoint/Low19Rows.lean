module
public import TrackMidpoint.Low19Tiles
import all TrackMidpoint.Low19Tiles
public meta import TrackMidpoint.Low19Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W19
import all TrackReference.W19
public meta import TrackReference.W19
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W19.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W19
    (Lean.mkConst `TrackReference.W19.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W19
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W19 940000 1544158 U W

#print axioms TrackMidpoint.Low.W19.factors.ok
#print axioms TrackMidpoint.Low.W19.rows.ok
