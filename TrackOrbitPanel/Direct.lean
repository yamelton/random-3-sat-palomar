module
public import TrackOrbitPanel.ColumnLists
import all TrackOrbitPanel.ColumnLists
public meta import TrackOrbitPanel.ColumnLists
public import TrackOrbitPanel.PositiveMoment
import all TrackOrbitPanel.PositiveMoment
public meta import TrackOrbitPanel.PositiveMoment
@[expose] public section


/-! The accelerated image test with exact moment and column calculations. -/
namespace OrbitPanel.Speed.ColumnLists
open PositiveMoment
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

noncomputable def acceleratedStep (r : ProjectionLists) (u : Params) (a : Model)
    (k i : ℕ) (x y : Vec) : Bool :=
  let v := preparePos a.tables x i
  Nat.beq k 3 && accelerated r u a.digits a.matrices v.1 v.2 y

theorem acceleratedStep_eq {r : ProjectionLists} {u : Params} {a : Model} (hu : u.Exact a.matrices)
    (ht : a.tables.Exact) (stableT : stableAll a.tables=true)
    (hr : r=table a.matrices) {k i : ℕ} {x y : Vec}
    (h : acceleratedStep r u a k i x y=true) : a.check k i x y=true := by
  rw [acceleratedStep,hr,accelerated_eq,Bool.and_eq_true,Nat.beq_eq] at h
  rw [h.1]
  exact to_signed hu ht stableT h.2

end OrbitPanel.Speed.ColumnLists

namespace OrbitPanel.Speed.ColumnLists
open Lean PositiveMoment
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  let m := mkConst `OrbitPanel.matrices
  verifyList `OrbitPanel.ProjectW `OrbitPanel.Speed.ColumnLists.ws
    (mkApp (mkConst `OrbitPanel.Matrices.weights) m)
  verifyList `OrbitPanel.ProjectX `OrbitPanel.Speed.ColumnLists.xs
    (mkApp (mkConst `OrbitPanel.Matrices.absWeights) m)
  verifyList `OrbitPanel.ProjectJ `OrbitPanel.Speed.ColumnLists.js
    (mkApp (mkConst `OrbitPanel.Matrices.products) m)
  Rows.check `OrbitPanel.Speed.ColumnLists.interpolationOK
    (mkApp (mkConst `OrbitPanel.Speed.PositiveMoment.stableAll) (mkConst `OrbitPanel.tables))

noncomputable def columns : ProjectionLists := ⟨ws,xs,js⟩

theorem columns_exact : columns=table matrices := by
  simp only [columns,table,ws.valid,xs.valid,js.valid]
  rfl

noncomputable def test := acceleratedStep columns

theorem convert (k i : ℕ) (x y : Vec) (h : test values model k i x y=true) :
    model.check k i x y=true :=
  acceleratedStep_eq (a:=model) values_exact tables_exact interpolationOK columns_exact h

#print axioms convert

def checker : Checker :=
  ⟨`OrbitPanel.Speed.ColumnLists.test,`OrbitPanel.Speed.ColumnLists.convert⟩

def provePanels := proveUsing checker

end OrbitPanel.Speed.ColumnLists
