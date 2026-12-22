module
public import TrackMidpoint.Low14Tiles
import all TrackMidpoint.Low14Tiles
public meta import TrackMidpoint.Low14Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W14
import all TrackReference.W14
public meta import TrackReference.W14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W14.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W14
    (Lean.mkConst `TrackReference.W14.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W14
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W14 970000 2470634 U W

#print axioms TrackMidpoint.Low.W14.factors.ok
#print axioms TrackMidpoint.Low.W14.rows.ok
