module
public import TrackMidpoint.Low16Tiles
import all TrackMidpoint.Low16Tiles
public meta import TrackMidpoint.Low16Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W16
import all TrackReference.W16
public meta import TrackReference.W16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W16.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W16
    (Lean.mkConst `TrackReference.W16.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W16
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W16 970000 1832883 U W

#print axioms TrackMidpoint.Low.W16.factors.ok
#print axioms TrackMidpoint.Low.W16.rows.ok
