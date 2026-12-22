module
public import TrackMidpoint.Low12Tiles
import all TrackMidpoint.Low12Tiles
public meta import TrackMidpoint.Low12Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W12
import all TrackReference.W12
public meta import TrackReference.W12
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W12.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W12
    (Lean.mkConst `TrackReference.W12.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W12
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W12 992000 3160444 U W

#print axioms TrackMidpoint.Low.W12.factors.ok
#print axioms TrackMidpoint.Low.W12.rows.ok
