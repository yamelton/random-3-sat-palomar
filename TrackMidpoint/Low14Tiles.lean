module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal14
import all TrackBatch.Proposal14
public meta import TrackBatch.Proposal14
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form14 1140
  TrackMidpoint.Low.Groups.generateTiles `TrackMidpoint.Low.W14 1140
    (Lean.mkConst `TrackBatch.Forms.form14) T 3

#print axioms TrackMidpoint.Low.W14.side.ok
#print axioms TrackMidpoint.Low.W14.tiles.ok
