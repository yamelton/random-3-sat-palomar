module
public import TrackBatch.CertificateWord
public import TrackOrbitPanel.Assembly
import all TrackOrbitPanel.Assembly
public import TrackOrbitPanel.Rows
import all TrackOrbitPanel.Rows
@[expose] public section


/-! Literal table constructors for all six projections. -/
namespace OrbitPanel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

/-- A column reserves 192 bits for each later accumulation. The
individual nonnegative entries usually fit in 64 bits. Leading zero
entries can be left out when reconstructing the same integer. -/
def Column.term (c : Column) :=
  let n := c.packed.log2 / 192 + 1
  let w := TrackBatch.CertificateWord.lanes 192 n 0 c.packed [3,2]
  mkApp4 (mkConst `OrbitPanel.Column.mk) w (mkRawNatLit c.shift)
    (mkRawNatLit c.span) (mkRawNatLit c.err)

def Column.read (e : Expr) : CoreM Column := do
  let #[p,s,n,v] := e.getAppArgs | throwError "Bad packed column"
  return ⟨← Rows.readNat p,← Rows.readNat s,← Rows.readNat n,← Rows.readNat v⟩

structure ProjectionKind where
  tag : Name
  functionName : Name
  function : LowData → Entries
  rows : ℕ
  cols : ℕ

namespace ProjectionKind

def first : ProjectionKind := ⟨`OrbitPanel.ProjectA,`OrbitPanel.coeff,coeff,1235,64⟩
def second : ProjectionKind := ⟨`OrbitPanel.ProjectB,`OrbitPanel.absCoeff,absCoeff,1235,64⟩
def third : ProjectionKind := ⟨`OrbitPanel.ProjectC,`OrbitPanel.curvature,curvature,1235,64⟩
def fourth : ProjectionKind := ⟨`OrbitPanel.ProjectW,`OrbitPanel.weight,weight,64,1235⟩
def fifth : ProjectionKind := ⟨`OrbitPanel.ProjectX,`OrbitPanel.absWeight,absWeight,64,1235⟩
def last : ProjectionKind := ⟨`OrbitPanel.ProjectJ,`OrbitPanel.jacobian,jacobian,1536,1235⟩

def spec (p : ProjectionKind) (low : Name) : Rows.Spec :=
  let f := mkApp (mkConst p.functionName) (mkConst low)
  ⟨p.tag,mkConst `OrbitPanel.Column,mkApp2 (mkConst `OrbitPanel.colTest) f (mkRawNatLit p.rows)⟩

def calculate (p : ProjectionKind) (d : LowData) (i : ℕ) :=
  (Column.compute (p.function d i) p.rows).term

def small (p : ProjectionKind) (low : Name) (d : LowData) : CoreM Unit := do
  let cut := if p.cols=64 then (fun i => 8*i) else (fun i => 65*i)
  (p.spec low).range (p.calculate d) cut (if p.cols=64 then 8 else 19)

def blocks (p : ProjectionKind) (low : Name) (d : LowData) (start stop : ℕ) : CoreM Unit := do
  for i in [start:stop] do
    (p.spec low).part (p.calculate d) (65*i) (65*(i+1))

def complete (p : ProjectionKind) (low : Name) : CoreM Unit :=
  (p.spec low).complete (fun i => 65*i) 19

def read (p : ProjectionKind) : CoreM Columns := do
  let u ← Rows.readAll p.tag p.cols Column.read
  return fun j => u[j]!

end ProjectionKind

def sixRead : CoreM Six := do
  return ⟨← ProjectionKind.first.read,← ProjectionKind.second.read,← ProjectionKind.third.read,
    ← ProjectionKind.fourth.read,← ProjectionKind.fifth.read,← ProjectionKind.last.read⟩

end OrbitPanel
