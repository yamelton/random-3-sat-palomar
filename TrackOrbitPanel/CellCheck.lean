module
public import TrackOrbitPanel.CellData
import all TrackOrbitPanel.CellData
public meta import TrackOrbitPanel.CellData
@[expose] public section


namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def rowCheck (c : Cells) (f : ℕ → PanelChecks.Panel) (n : ℕ) :=
  all n fun i => (c i).test (f i)

def rowTest (k : ℕ) := rowCheck (if k=3 then cells3 else cells4) (TrackPanels.row k) (TrackPanels.count k)

run_cmd Lean.Elab.Command.liftCoreM do
  for k in [3,4] do
    let n := mkRawNatLit k
    let name := if k=3 then `OrbitPanel.rows3OK else `OrbitPanel.rows4OK
    Emit.checked name (mkApp (mkConst `OrbitPanel.rowTest) n)

theorem cells3_exact : exactCells cells3 3 :=
  (all_iff (n:=TrackPanels.count 3) (p:=fun i => (cells3 i).test (TrackPanels.row 3 i))).mp (show rowCheck cells3 (TrackPanels.row 3) (TrackPanels.count 3)=true from rows3OK)

theorem cells4_exact : exactCells cells4 4 :=
  (all_iff (n:=TrackPanels.count 4) (p:=fun i => (cells4 i).test (TrackPanels.row 4 i))).mp (show rowCheck cells4 (TrackPanels.row 4) (TrackPanels.count 4)=true from rows4OK)

#print axioms cells3_exact
#print axioms cells4_exact
end OrbitPanel

