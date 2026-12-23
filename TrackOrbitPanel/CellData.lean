module
public import TrackOrbitPanel.Group
import all TrackOrbitPanel.Group
public import TrackOrbitPanel.Emit
import all TrackOrbitPanel.Emit
@[expose] public section


/-! Compact candidate encodings of the printed panel endpoints. -/
namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private meta def quoteCell (v : PanelChecks.Panel) : Expr :=
  let word := fun (a : Array ℕ) => mkRawNatLit (a.foldr (fun x z => x+(z <<< 32)) 0)
  mkApp3 (mkConst `OrbitPanel.Cell.mk) (word v.lower) (word v.upper) (mkRawNatLit v.entry)

private meta def quoteCells (k : ℕ) :=
  Emit.lookup (mkConst `OrbitPanel.Cell) ((TrackPanels.data k).panels.map quoteCell)

elab "orbitCellsThree%" : term => pure (quoteCells 3)
elab "orbitCellsFour%" : term => pure (quoteCells 4)

def cells3 : Cells := orbitCellsThree%
def cells4 : Cells := orbitCellsFour%

theorem depth3 : Depth cells3 (TrackPanels.count 3)=49 := by decide
theorem depth4 : Depth cells4 (TrackPanels.count 4)=31 := by decide

end OrbitPanel
