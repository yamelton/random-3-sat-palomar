module
public import TrackOrbitPanel.Weights
import all TrackOrbitPanel.Weights
@[expose] public section

namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
open TrackGrams (PackedRow aVal g w packedEval)
set_option maxHeartbeats 30000
set_option maxRecDepth 8192

def tailWord (p : PackedRow) := ((realAt p 256).abs.add (imAt p).abs).grid.h

theorem upperGrid_eq (a : R) : a.grid.h.val=(toGrid a.asI).hi :=
  congrArg Grid.hi (R.grid_eq a)

theorem tail_summary (x y : R) (r i t : I)
    (hr : x.asI=r) (hi : y.asI=i)
    (ht : t=add (absI r) (absI i)) :
    (x.abs.add y.abs).grid.h.val=(toGrid t).hi := by
  rw [upperGrid_eq,R.add_eq,R.abs_eq,R.abs_eq,hr,hi,ht]

end OrbitPanel
namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
open TrackGrams (PackedRow aVal g w packedEval)
set_option maxHeartbeats 30000
set_option maxRecDepth 8192
theorem tailWord_eq {b : Basis} (hb : b.Exact) {n j : ℕ} (hn : n<19) (hj : j<513) :
    ((realAt (b.rows n j) 256).abs.add (imAt (b.rows n j)).abs).grid.h.val=(toGrid (node n j).tail).hi := by
  have re := realAt_eq hb hn hj (le_rfl : 256≤256)
  exact tail_summary (realAt (b.rows n j) 256) (imAt (b.rows n j)) (aVal n j 256).re (aVal n j 256).im (node n j).tail
    re (imAt_eq hb hn hj) (TrackGrams.ref_tail n j)

end OrbitPanel
