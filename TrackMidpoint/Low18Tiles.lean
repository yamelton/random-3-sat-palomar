module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal18
import all TrackBatch.Proposal18
public meta import TrackBatch.Proposal18
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form18 1730
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W18 1730
    (Lean.mkConst `TrackBatch.Forms.form18) T 3

#print axioms TrackMidpoint.Low.W18.side.ok
#print axioms TrackMidpoint.Low.W18.tiles.ok
