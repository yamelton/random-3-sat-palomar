module
public import TrackMidpoint.Low07Tiles
import all TrackMidpoint.Low07Tiles
public meta import TrackMidpoint.Low07Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W07
import all TrackReference.W07
public meta import TrackReference.W07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W07.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W07
    (Lean.mkConst `TrackReference.W07.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W07
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W07 992000 955601 U W

#print axioms TrackMidpoint.Low.W07.factors.ok
#print axioms TrackMidpoint.Low.W07.rows.ok
