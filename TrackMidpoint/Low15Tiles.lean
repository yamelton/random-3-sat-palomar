module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal15
import all TrackBatch.Proposal15
public meta import TrackBatch.Proposal15
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form15 1200
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W15 1200
    (Lean.mkConst `TrackBatch.Forms.form15) T 3

#print axioms TrackMidpoint.Low.W15.side.ok
#print axioms TrackMidpoint.Low.W15.tiles.ok
