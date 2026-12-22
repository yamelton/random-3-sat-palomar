module
public import TrackMidpoint.Low10Tiles
import all TrackMidpoint.Low10Tiles
public meta import TrackMidpoint.Low10Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W10
import all TrackReference.W10
public meta import TrackReference.W10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W10.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W10
    (Lean.mkConst `TrackReference.W10.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W10
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W10 992000 3087681 U W

#print axioms TrackMidpoint.Low.W10.factors.ok
#print axioms TrackMidpoint.Low.W10.rows.ok
