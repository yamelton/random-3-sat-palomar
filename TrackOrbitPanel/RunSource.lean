module
public import TrackOrbitPanel.MatrixData
import all TrackOrbitPanel.MatrixData
public import TrackOrbitPanel.CellData
import all TrackOrbitPanel.CellData
public import TrackOrbitPanel.GridTable
import all TrackOrbitPanel.GridTable
public import TrackOrbitPanel.TrajectoryProof
import all TrackOrbitPanel.TrajectoryProof
@[expose] public section


namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

noncomputable def model : Model := ⟨tables,digits,matrices⟩

theorem model_exact : model.Exact := ⟨tables_exact,digits_exact,matrices_exact⟩

#print axioms model_exact

def runSpec (m : Matrices) (k : ℕ) : Run.Spec :=
  let a := (⟨tables,digits,m⟩ : Model)
  if k=3 then ⟨a,`OrbitPanel.model,cells3,`OrbitPanel.cells3,k,`OrbitPanel.Trajectory3⟩
  else ⟨a,`OrbitPanel.model,cells4,`OrbitPanel.cells4,k,`OrbitPanel.Trajectory4⟩

def provePanels (k start stop : ℕ) : CoreM Unit := do
  let s := runSpec (← matricesRead) k
  for i in [start:stop] do s.panel i

def proveSuite (k count : ℕ) (name : Name) : CoreM Unit :=
  (runSpec default k).suite count name

end OrbitPanel
