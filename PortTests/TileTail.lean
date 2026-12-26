module
public import TrackMidpoint.TileGroups
import all TrackMidpoint.TileGroups
public meta import TrackMidpoint.TileGroups
public import TrackMidpoint.Wide
import all TrackMidpoint.Wide
public meta import TrackMidpoint.Wide
public import TrackBatch.Proposal09
import all TrackBatch.Proposal09
public meta import TrackBatch.Proposal09
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-! Exercise the first and last diagonal slots and an independent
off-diagonal slot. Compare with the unsplit sum at both ends of a tile. -/
namespace PortTests.TileTail
open Lean TrackMidpoint TrackMidpoint.Low
open TrackMidpoint.Low.Emit TrackMidpoint.Low.Groups
run_cmd Lean.Elab.Command.liftCoreM do
  let T ← TrackBatch.Forms.Generation.read `TrackBatch.Forms.form09 830
  let s ← setup `PortTests.TileTail.data (← front 830) T (mkConst `TrackBatch.Forms.form09)
  let h := commonStart s.T 830
  unless h == 640 do throwError "unexpected start {h}"
  let headRows := s.A.extract 0 h
  let diag ← shared s h 0
  let off ← shared s h 1
  for slot in [0,3,24] do
    let q := if slot/5 == slot%5 then diag else off
    prepareSplit s q slot
    let a := slot/5
    let b := slot%5
    let whole := part s.A T a b
    let v := whole.extract 0 h
    for d in [0,20] do
      let z := proposal s.A whole s.sx d
      unless z == finish 830 s.sx (rawSum headRows v d + q.sums[d]!) do
        throwError "tile mismatch at {slot}/{d}"
      let _ ← group s q headRows v (slot*21+d) 1 true
    let _ ← group s q headRows v (slot*21+9) 3 true
  IO.println s!"Shared {830-h}/830 rows. Checked 15 tiles."
#print axioms TrackMidpoint.Low.Direct.split_valid
end PortTests.TileTail
