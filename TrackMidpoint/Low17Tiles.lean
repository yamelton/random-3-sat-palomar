module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal17
import all TrackBatch.Proposal17
public meta import TrackBatch.Proposal17
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form17 1500
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W17 1500
    (Lean.mkConst `TrackBatch.Forms.form17) T 3

#print axioms TrackMidpoint.Low.W17.side.ok
#print axioms TrackMidpoint.Low.W17.tiles.ok
