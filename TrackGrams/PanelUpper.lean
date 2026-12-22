module
public import TrackGrams.PanelProof
import all TrackGrams.PanelProof
public import TrackGrams.PanelRows
import all TrackGrams.PanelRows
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

noncomputable def panelUpper (k i h : ℕ) :=
  digit (PanelRows.table (Panel.index k i)).high h

noncomputable def panelLower (k i h : ℕ) :=
  digit (PanelRows.table (Panel.index k i)).low h

theorem panel_ready {k i : ℕ} (hk : k=3 ∨ k=4) (hi : i < TrackPanels.count k) :
    groupBox k i = some ((PanelRows.table (Panel.index k i)).block k i) := by
  have v : TrackPanels.Valid k := by
    rcases hk with rfl|rfl
    · exact TrackPanels.v3
    · exact TrackPanels.v4
  rw [v.group TrackPanels.verifiedProfile hi,(panel_match PanelRows.valid v hi).block]

theorem panel_upper {k i h : ℕ} (hk : k=3 ∨ k=4) (hi : i < TrackPanels.count k) (hh : h < 256) :
    ((groupBox k i).getD default).upper[h]! = point (panelUpper k i h) := by
  rw [panel_ready hk hi]
  change (row _ headSize)[h]! = _
  rw [row_get _ (show h < headSize from hh)]
  rfl

theorem panel_lower {k i h : ℕ} (hk : k=3 ∨ k=4) (hi : i < TrackPanels.count k) (hh : h < 256) :
    ((groupBox k i).getD default).lower[h]! = point (panelLower k i h) := by
  rw [panel_ready hk hi]
  change (row _ headSize)[h]! = _
  rw [row_get _ (show h < headSize from hh)]
  rfl

#print axioms panel_upper
#print axioms panel_lower

end TrackGrams
