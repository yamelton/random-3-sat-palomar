module
public import TrackOrbitPanel.Bands
import all TrackOrbitPanel.Bands
public meta import TrackOrbitPanel.Bands
public import TrackOrbitPanel.ScalarData
import all TrackOrbitPanel.ScalarData
public meta import TrackOrbitPanel.ScalarData
@[expose] public section


namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def gaussSpec : Rows.Spec :=
  ⟨`OrbitPanel.GaussRows,mkConst `OrbitPanel.Band,
    mkApp (mkConst `OrbitPanel.gaussTest) (mkConst `OrbitPanel.scalars)⟩

run_cmd Lean.Elab.Command.liftCoreM <|
  gaussSpec.range (fun j => (gaussLine scalars j).term) (fun i => i*27) 19

noncomputable def gaussData := GaussRows.table

theorem gaussValid : Rows.At (gaussTest scalars) 0 513 gaussData := GaussRows.valid

#print axioms gaussValid

def gaussRead : CoreM (ℕ → Band) := do
  let a ← Rows.readAll `OrbitPanel.GaussRows 513 Band.read
  return fun j => a[j]!

end OrbitPanel
