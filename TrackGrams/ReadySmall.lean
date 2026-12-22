module
public import TrackGrams.Ready
import all TrackGrams.Ready
public import TrackGrams.SmallFamily
import all TrackGrams.SmallFamily
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem proof_small {k code T count : ℕ} {c : Catalog}
    {f : ℕ → Frame} {s : ℕ → Slice} {u : ℕ → ℕ} {a : ℕ → RawEntry} {g : ℕ → Steps}
    (v : TrackPanels.Valid k)
    (n : TrackPanels.count k/smallStride k=count)
    (t : T=duration k) (d : gramDim code=maxActive k) (l : code<3)
    (h : c.OK)
    (F : Table.Valid Frame (smallAccept k PanelRows.table) 0 count f)
    (S : Table.Valid Slice (sliceTest T c.nodes f) 0 (count*span T) s)
    (U : Table.Valid ℕ (packTest code T f s c.weights) 0 (count*8*T) u)
    (M : Table.Valid RawEntry (matrixTest ((Run.mk code T f s u).trial c)) 0 (153*count) a)
    (P : Table.Valid Steps (trialPivot k f a) 0 count g) :
    decide (certifiedBlocks k count=true)=true := by
  have E : T=8 ∨ T=12 := by rw [t]; unfold duration; split <;> decide
  have R := finish_run (count:=count) (task:=panelTask k) h E l
    (fun _ => rfl) (fun i hi => F i (Nat.zero_le _) hi) S U M P
  exact finish_grouped v n R t d

end TrackGrams
