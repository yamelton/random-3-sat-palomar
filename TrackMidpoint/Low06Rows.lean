module
public import TrackMidpoint.Low06Tiles
import all TrackMidpoint.Low06Tiles
public meta import TrackMidpoint.Low06Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W06
import all TrackReference.W06
public meta import TrackReference.W06
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W06.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W06
    (Lean.mkConst `TrackReference.W06.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W06
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W06 992000 945595 U W

#print axioms TrackMidpoint.Low.W06.factors.ok
#print axioms TrackMidpoint.Low.W06.rows.ok
