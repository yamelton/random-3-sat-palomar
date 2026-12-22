module
public import Mathlib.Tactic
public import TrackGrams.RawGram
import all TrackGrams.RawGram
@[expose] public section


/-! Collapse the moment recurrence to a scalar lookup with the same
boundary value. The width is irrelevant away from the boundary. -/
namespace TrackGrams.Moment
open SPA SPA.Global SPA.ThreeBox
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

structure Parts where
  pos : Nat
  neg : Nat

def Parts.int (p : Parts) := (p.pos : ℤ) - p.neg

def difference (a b : Nat) (x y : Parts) : Parts :=
  ⟨Nat.add (Nat.mul a x.pos) (Nat.mul b y.neg),
    Nat.add (Nat.mul a x.neg) (Nat.mul b y.pos)⟩

def row : Nat → Nat → Parts :=
  Nat.rec (motive:=fun _ => Nat → Parts) (fun _ => ⟨1,0⟩) fun _ p r =>
    difference (Nat.mul r (Nat.succ r)) (Nat.mul r r) (p (Nat.add r 2)) (p r)

private theorem get_eq {α : Type} {n : ℕ} (a : Vector α n) (i : Fin n) :
    a.get i = a[i.val] := rfl

theorem row_get (j w r : Nat) (h : r < w) :
    (momentRow j w).get ⟨r,h⟩ = (row j r).int := by
  induction j generalizing w r with
  | zero =>
    rw [momentRow,get_eq,Vector.getElem_replicate]
    rfl
  | succ j ih =>
    rw [momentRow,get_eq,Vector.getElem_ofFn]
    change (↑(r*(r+1):Nat) : ℤ) * (momentRow j (w+2)).get ⟨r+2,by omega⟩ -
      (↑(r*r:Nat) : ℤ) * (momentRow j (w+2)).get ⟨r,by omega⟩ =
      (difference (r*(r+1)) (r*r) (row j (r+2)) (row j r)).int
    rw [ih,ih]
    simp only [Parts.int,difference,Nat.mul_eq,Nat.add_eq]
    push_cast
    ring

def moments (n d : Nat) : Box :=
  let m := if n=0 then 2 else n
  let c : ℤ := if n=0 then 4 else 2
  Array.ofFn fun j : Fin (d+1) =>
    rat (c*(row j.val m).int) (m*2^(m+2*j.val))

theorem moments_eq (n d : Nat) : moments n d = evenMoments n d := by
  simp only [moments,evenMoments,row_get]

def entry (i : Nat) (r : RawGram) :=
  let d := gramDim (i/8)
  let pol := features (i%8) d
  let mo := moments (i%8) d
  r.test (triangleTable (fun a b => gramEntry pol[a]! pol[b]! mo) d) (triangle d 0)

theorem checked (a b : Nat) (f : Nat → RawGram) (h : Table.Valid RawGram entry a b f) :
    Table.Valid RawGram gramTestAt a b f := by
  intro i hi hj
  simpa only [entry,moments_eq,gramTestAt,modeGram] using h i hi hj

open Lean

def group (a b : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let p := GramCells.plan
  let v ← Table.build {p with test:=mkConst `TrackGrams.Moment.entry} GramCells.make a b
  let pf := mkApp4 (mkConst `TrackGrams.Moment.checked)
    (mkRawNatLit a) (mkRawNatLit b) v.tree v.proof
  p.register a b (p.treeKey a) (p.proofKey a) {v with proof:=pf}
  IO.println s!"{p.tag} [{a},{b}) {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

end TrackGrams.Moment
