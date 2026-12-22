module
public import TrackOrbitPanel.Weights
import all TrackOrbitPanel.Weights
public import TrackOrbitPanel.GaussData
import all TrackOrbitPanel.GaussData
public import TrackOrbitPanel.SegmentData
import all TrackOrbitPanel.SegmentData
public import TrackGrams.OrbitTable
import all TrackGrams.OrbitTable
@[expose] public section


/-! Quadrature basis and utilities for reading already checked numeral
fields to propose further closed candidates. -/
namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

noncomputable def basis : Basis := ⟨scalars,tables,gaussData,TrackGrams.packedAt⟩

theorem basis_exact : basis.Exact :=
  ⟨scalars_exact,tables_exact,gaussValid,fun _ hn _ hj => TrackGrams.packed_at hn hj⟩

#print axioms basis_exact

def packedRead (env : Environment) (n j : ℕ) : CoreM TrackGrams.PackedRow := do
  let name := TrackGrams.RowTable.orbit.row n j
  let some (.defnInfo d) := env.find? name | throwError "Missing coefficient row {name}"
  let #[l,h,a,b,c,e] := d.value.getAppArgs | throwError "Bad coefficient row {name}"
  return ⟨← Rows.readNat l,← Rows.readNat h,← Rows.readNat a,← Rows.readNat b,
    ← Rows.readNat c,← Rows.readNat e⟩

def basisRead (first stop : ℕ) : CoreM Basis := do
  let env ← getEnv
  let mut xs := #[]
  for n in [first:stop] do
    for j in [:513] do xs := xs.push (← packedRead env n j)
  let rows := fun n j => xs[(n-first)*513+j]?.getD TrackGrams.packedStart
  return ⟨scalars,tables,← gaussRead,rows⟩

def rawZ (v : Z) := mkApp2 (mkConst `OrbitPanel.Z.mk) (mkRawNatLit v.nat) (mkRawNatLit v.debt)
def rawR (x : R) := mkApp2 (mkConst `OrbitPanel.R.mk) (rawZ x.l) (rawZ x.h)

def readZ (e : Expr) : CoreM Z := do
  let #[p,n] := e.getAppArgs | throwError "Bad signed numeral"
  return ⟨← Rows.readNat p,← Rows.readNat n⟩

def readR (e : Expr) : CoreM R := do
  let #[l,h] := e.getAppArgs | throwError "Bad interval"
  return ⟨← readZ l,← readZ h⟩

end OrbitPanel
