module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal03
import all TrackBatch.Proposal03
public meta import TrackBatch.Proposal03
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form03 1320
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W03 1320
    (Lean.mkConst `TrackBatch.Forms.form03) T 3

#print axioms TrackMidpoint.Low.W03.side.ok
#print axioms TrackMidpoint.Low.W03.tiles.ok
