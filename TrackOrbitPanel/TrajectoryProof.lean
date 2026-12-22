module
public import TrackOrbitPanel.Group
import all TrackOrbitPanel.Group
public import TrackOrbitPanel.Rows
import all TrackOrbitPanel.Rows
@[expose] public section


/-! Generating the trajectory witnesses. A candidate box has 64 pairs of
grid endpoints. Every individual image equation and both final margins
are then checked by the kernel against the specified model constants. -/
namespace OrbitPanel.Run
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def pack (x : Vec) : Tape :=
  iter 64 ⟨0,0⟩ fun r s =>
    let v := x r
    let bits := Nat.mul r 64
    ⟨Nat.add s.l (Nat.shiftLeft (Nat.shiftRight v.l.nat 324) bits),
      Nat.add s.h (Nat.shiftLeft (Nat.shiftRight v.h.nat 324) bits)⟩

/-- The witness generator materializes the node array once. The Boolean
checked in each leaf still uses the original functional definition. -/
def candidate (m : Model) (k i : ℕ) (x : Vec) : Tape :=
  let v := (prepare m.tables x k i).2
  let f := front m.matrices v
  let dv : Array Node := Array.ofFn fun j : Fin 1235 => damp m.digits m.matrices v f j.val
  let d := fun j : ℕ => dv[j]!
  let u := rear m.matrices d
  pack (fun r => rowAt m.matrices d u r (errAt m.matrices v d u r))

def tapeTerm (x : Tape) :=
  mkApp (mkConst `OrbitPanel.Tape.vec)
    (mkApp2 (mkConst `OrbitPanel.Tape.mk) (mkRawNatLit x.l) (mkRawNatLit x.h))

structure Spec where
  model : Model
  constModel : Name
  cells : Cells
  constCells : Name
  k : ℕ
  tag : Name

structure Value where
  vec : Vec
  term : Expr

namespace Spec

def key (s : Spec) (i : ℕ) := Name.num s.tag i

def checkStep (s : Spec) (i n : ℕ) (x : Value) : CoreM (Value × Expr) := do
  let st ← IO.monoMsNow
  let z := candidate s.model s.k i x.vec
  let v : Value := ⟨z.vec,tapeTerm z⟩
  let name := Name.num (s.key i ++ `image) n
  Rows.check name (mkApp5 (mkConst `OrbitPanel.Model.check) (mkConst s.constModel) (mkRawNatLit s.k)
    (mkRawNatLit i) x.term v.term)
  IO.println s!"Checked {name} in {(← IO.monoMsNow)-st} ms."
  (← IO.getStdout).flush
  return (v,mkConst name)

def margin (s : Spec) (i : ℕ) (kind : Name) (cut : Expr) (x : Value) : CoreM Expr := do
  let c := mkApp (mkConst s.constCells) (mkRawNatLit i)
  let y := mkApp (mkConst `OrbitPanel.Cell.inner) c
  let slack := mkApp2 (mkConst `OrbitPanel.slack) x.term y
  let name := s.key i ++ kind
  Rows.check name (mkApp2 (mkConst `OrbitPanel.R.below) cut slack)
  return mkConst name

def panel (s : Spec) (i : ℕ) : CoreM Unit := Rows.timed s!"Panel {s.k}/{i}" do
  let a := mkConst s.constModel
  let k := mkRawNatLit s.k
  let j := mkRawNatLit i
  let c := mkApp (mkConst s.constCells) j
  let v := s.cells i
  let (x,hx) ← s.checkStep i 0 ⟨v.outer,mkApp (mkConst `OrbitPanel.Cell.outer) c⟩
  let sx ← s.margin i `inside (mkApp (mkConst `OrbitPanel.imageCut) k) x
  let mut y : Value :=
    ⟨initial s.model.tables,mkApp (mkConst `OrbitPanel.initial) (mkApp (mkConst `OrbitPanel.Model.tables) a)⟩
  let mut hy := mkApp3 (mkConst `OrbitPanel.Chain.start) a k j
  for n in [:v.steps] do
    let (z,hz) ← s.checkStep i (n+1) y
    hy := mkApp8 (mkConst `OrbitPanel.Chain.step) a k j (mkRawNatLit n) y.term z.term hy hz
    y := z
  let sy ← s.margin i `enters (mkConst `OrbitPanel.entryCut) y
  let claim := mkApp4 (mkConst `OrbitPanel.Finished) a k j c
  let proof := mkAppN (mkConst `OrbitPanel.finish) #[a,k,j,c,x.term,y.term,hx,sx,hy,sy]
  Rows.prove (s.key i ++ `valid) claim proof

def suite (s : Spec) (n : ℕ) (name : Name) : CoreM Unit := do
  let a := mkConst s.constModel
  let c := mkConst s.constCells
  let k := mkRawNatLit s.k
  let mut p := mkApp3 (mkConst `OrbitPanel.suite0) a c k
  for i in [:n] do
    p := mkApp6 (mkConst `OrbitPanel.suiteNext) a c k (mkRawNatLit i) p (mkConst (s.key i ++ `valid))
  Rows.prove name (mkApp4 (mkConst `OrbitPanel.Suite) a c k (mkRawNatLit n)) p

end Spec
end OrbitPanel.Run


