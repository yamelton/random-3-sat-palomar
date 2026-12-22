module
public import TrackMidpoint.Low08Tiles
import all TrackMidpoint.Low08Tiles
public meta import TrackMidpoint.Low08Tiles
public import TrackMidpoint.LowExecution
import all TrackMidpoint.LowExecution
public meta import TrackMidpoint.LowExecution
public import TrackReference.W08
import all TrackReference.W08
public meta import TrackReference.W08
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let ss ← TrackReference.Windows.Build.loadRows `TrackReference.W08.rows
  let d := (Array.range 830).map (fun i => ss[i/5]!.atD (i%5))
  let U ← TrackMidpoint.Low.Execution.certifyFactors `TrackMidpoint.Low.W08
    (Lean.mkConst `TrackReference.W08.d) d
  let W ← TrackMidpoint.Low.Emit.loadTiles `TrackMidpoint.Low.W08
  let _ ← TrackMidpoint.Low.Execution.generateRows `TrackMidpoint.Low.W08 992000 1614084 U W

#print axioms TrackMidpoint.Low.W08.factors.ok
#print axioms TrackMidpoint.Low.W08.rows.ok
