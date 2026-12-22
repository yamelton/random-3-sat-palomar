module
public import TrackOrbitPanel.BasisData
import all TrackOrbitPanel.BasisData
public import TrackOrbitPanel.High
import all TrackOrbitPanel.High
@[expose] public section


namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def highSpec : Rows.Spec :=
  ⟨`OrbitPanel.HighRows,mkConst `OrbitPanel.R,
    mkApp (mkConst `OrbitPanel.highTest) (mkConst `OrbitPanel.basis)⟩

def proveHigh (start stop : ℕ) : CoreM Unit := do
  let b ← basisRead (start/64) ((stop+63)/64)
  for n in [start/64:(stop+63)/64] do
    highSpec.part (fun i => rawR (highSum b (i/64) (i%64) 448))
      (max start (64*n)) (min stop (64*(n+1)))

end OrbitPanel
