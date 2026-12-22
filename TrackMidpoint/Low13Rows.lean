module
public import TrackMidpoint.Low13Tiles
import all TrackMidpoint.Low13Tiles
public meta import TrackMidpoint.Low13Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W13
import all TrackReference.W13
public meta import TrackReference.W13
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W13.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W13
    (Lean.mkConst `TrackReference.W13.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W13
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W13 970000 2442918 U W

#print axioms TrackMidpoint.Low.W13.factors.ok
#print axioms TrackMidpoint.Low.W13.rows.ok
