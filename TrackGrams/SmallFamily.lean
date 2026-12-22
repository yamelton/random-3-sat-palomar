module
public import TrackGrams.FamilyProof
import all TrackGrams.FamilyProof
public import TrackGrams.SmallBridge
import all TrackGrams.SmallBridge
public import TrackGrams.PanelUpper
import all TrackGrams.PanelUpper
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

noncomputable def panelTask (k j : ℕ) :=
  smallTask k j (PanelRows.table (Panel.index k (j*smallStride k)))

theorem group_output {k j : ℕ} (v : TrackPanels.Valid k)
    (hj : j<TrackPanels.count k/smallStride k) :
    ∃ b, boundsGroup (TrackPanels.domains k) (j*smallStride k) (smallStride k)=some b ∧
      groupedTask k b=panelTask k j := by
  let i := j*smallStride k
  have I : i<TrackPanels.count k := by
    unfold i
    rcases v.small with rfl|rfl <;> norm_num [TrackPanels.count,smallStride] at * <;> omega
  have E : TrackPanels.base k i=i := by
    unfold i
    rcases v.small with rfl|rfl <;> norm_num [TrackPanels.base,smallStride] <;> omega
  obtain ⟨p,h,_⟩ := v.indices I
  have Q : boundsGroup (TrackPanels.domains k) (TrackPanels.base k i) (smallStride k)=
      some (TrackPanels.block k i) :=
    (v.forGroup TrackPanels.verifiedProfile I).result v p h
  rw [E,(panel_match PanelRows.valid v I).block] at Q
  refine ⟨_,Q,?_⟩
  rcases v.small with rfl|rfl <;> rfl

theorem finish_grouped {k n : ℕ} {r : Run} {c : Catalog} {u : ℕ → RawEntry}
    (v : TrackPanels.Valid k)
    (size : TrackPanels.count k/smallStride k=n)
    (h : r.Finished c n u (panelTask k))
    (ht : r.T=duration k) (hd : gramDim r.code=maxActive k) :
    decide (certifiedBlocks k n=true)=true := by
  have E : fourierTables (duration k) (maxActive k)=some (r.work c).tables := by
    have X := h.checked.work.tables
    rwa [show (r.work c).dim=maxActive k from hd,show (r.work c).T=duration k from ht] at X
  have S : (TrackPanels.domains k).size/smallStride k=n := by
    rw [TrackPanels.domains,Array.size_ofFn,size]
  refine finish_small v.small v.family S E ?_
  intro j hj
  obtain ⟨b,B,Q⟩ := group_output v (hj.trans_eq size.symm)
  exact ⟨b,B,Q.symm ▸ h.run j hj⟩

end TrackGrams
