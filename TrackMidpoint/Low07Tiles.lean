module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal07
import all TrackBatch.Proposal07
public meta import TrackBatch.Proposal07
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form07 840
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W07 840
    (Lean.mkConst `TrackBatch.Forms.form07) T 3

#print axioms TrackMidpoint.Low.W07.side.ok
#print axioms TrackMidpoint.Low.W07.tiles.ok
