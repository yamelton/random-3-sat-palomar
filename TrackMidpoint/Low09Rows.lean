module
public import TrackMidpoint.Low09Tiles
import all TrackMidpoint.Low09Tiles
public meta import TrackMidpoint.Low09Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W09
import all TrackReference.W09
public meta import TrackReference.W09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W09.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W09
    (Lean.mkConst `TrackReference.W09.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W09
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W09 992000 2434533 U W

#print axioms TrackMidpoint.Low.W09.factors.ok
#print axioms TrackMidpoint.Low.W09.rows.ok
