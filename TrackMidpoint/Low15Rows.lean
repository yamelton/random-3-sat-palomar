module
public import TrackMidpoint.Low15Tiles
import all TrackMidpoint.Low15Tiles
public meta import TrackMidpoint.Low15Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W15
import all TrackReference.W15
public meta import TrackReference.W15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W15.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W15
    (Lean.mkConst `TrackReference.W15.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W15
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W15 970000 1816257 U W

#print axioms TrackMidpoint.Low.W15.factors.ok
#print axioms TrackMidpoint.Low.W15.rows.ok
