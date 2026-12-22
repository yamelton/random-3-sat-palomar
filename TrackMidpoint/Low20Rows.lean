module
public import TrackMidpoint.Low20Tiles
import all TrackMidpoint.Low20Tiles
public meta import TrackMidpoint.Low20Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W20
import all TrackReference.W20
public meta import TrackReference.W20
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W20.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W20
    (Lean.mkConst `TrackReference.W20.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W20
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W20 940000 1559526 U W

#print axioms TrackMidpoint.Low.W20.factors.ok
#print axioms TrackMidpoint.Low.W20.rows.ok
