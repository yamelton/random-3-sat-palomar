module
public import TrackMidpoint.Low11Tiles
import all TrackMidpoint.Low11Tiles
public meta import TrackMidpoint.Low11Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W11
import all TrackReference.W11
public meta import TrackReference.W11
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W11.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W11
    (Lean.mkConst `TrackReference.W11.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W11
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W11 992000 3121827 U W

#print axioms TrackMidpoint.Low.W11.factors.ok
#print axioms TrackMidpoint.Low.W11.rows.ok
