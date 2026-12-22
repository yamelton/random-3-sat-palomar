module
public import TrackMidpoint.Low18Tiles
import all TrackMidpoint.Low18Tiles
public meta import TrackMidpoint.Low18Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W18
import all TrackReference.W18
public meta import TrackReference.W18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W18.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W18
    (Lean.mkConst `TrackReference.W18.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W18
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W18 940000 1528475 U W

#print axioms TrackMidpoint.Low.W18.factors.ok
#print axioms TrackMidpoint.Low.W18.rows.ok
