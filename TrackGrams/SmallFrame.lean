module
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
public import TrackGrams.PanelProof
import all TrackGrams.PanelProof
public meta import TrackGrams.PanelProof
public import TrackGrams.FrameBridge
import all TrackGrams.FrameBridge
public meta import TrackGrams.FrameBridge
public import TrackGrams.Slice
import all TrackGrams.Slice
public meta import TrackGrams.Slice
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def smallTask (k j : ℕ) (p : Panel) : Task :=
  let b := p.block k (j*smallStride k)
  ⟨k,b,qBound k,rat 1 (if k=3 then 2 else 10),b.left,b.right⟩

def smallAccept (k : ℕ) (t : ℕ → Panel) (j : ℕ) (r : Frame) :=
  frameAccept (smallTask k j (t (Panel.index k (j*smallStride k)))) r

namespace SmallFrame
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| Accessibility.extend [`TrackGrams.smallAccept]

def plan (k : Nat) : Table.Plan :=
  ⟨if k=3 then `TrackGrams.ThreeFrames else `TrackGrams.FourFrames,
    mkConst `TrackGrams.Frame,mkApp2 (Accessibility.reduced `TrackGrams.smallAccept)
      (mkRawNatLit k) (mkConst `TrackGrams.PanelRows.table)⟩

def make (k j : Nat) : CoreM Expr := do
  let i := Panel.index k (j*smallStride k)
  let #[l,h] ← Readback.numbers (PanelData.plan.valueKey i) | throwError s!"Unknown panel {i}"
  FrameTable.proposal (fun j => smallTask k j ⟨l,h⟩) j

end SmallFrame
end TrackGrams
