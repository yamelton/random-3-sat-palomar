module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal10
import all TrackBatch.Proposal10
public meta import TrackBatch.Proposal10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form10 850
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W10 850
    (Lean.mkConst `TrackBatch.Forms.form10) T 3

#print axioms TrackMidpoint.Low.W10.side.ok
#print axioms TrackMidpoint.Low.W10.tiles.ok
