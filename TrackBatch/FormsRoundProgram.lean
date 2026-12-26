module
public import TrackBatch.FormsChunked
import all TrackBatch.FormsChunked
@[expose] public section


/-! Specialize the fixed 10×10 integer arithmetic to each window.
As with the price sum, first check equality of the programs on
arbitrary inputs in the kernel. -/
namespace TrackBatch.Forms
open TrackPower

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem packedRow (f s : Nat) (xs : Parts) (prices : Nat → Nat) (i w : Nat)
    (g : Nat → Nat) (hg : g = fun p => fullWord p xs)
    (r : Nat → Nat → Nat × Bool) (hr : r = fun p z => Dense.assemble 64 (entries f p z) 100 0)
    (p : Nat) (he : prices i = p) (hp : priceFits s p = true)
    (hz : r p (g p) = (w,true)) : FormRow f s xs prices i w := by
  subst r
  exact programRow f s xs prices i w g hg p he hp hz

/-- Reuse an already checked row only when both the input and the complete
output word agree. The kernel checks these equalities at every reuse. -/
theorem sameRow (f s : Nat) (xs : Parts) (prices : Nat → Nat) (i j w z : Nat)
    (h : FormRow f s xs prices i w) (hp : prices j = prices i) (hw : z = w) :
    FormRow f s xs prices j z := by
  unfold FormRow at *
  rw [hp,hw]
  exact h

namespace Generation.Round
open Lean Index.Build

def roundName (tag : String) := candidates tag ++ `round

def up (x : Expr) (n : Nat) := mkApp2 (mkConst ``Nat.shiftLeft) x (nat n)
def down (x : Expr) (n : Nat) := mkApp2 (mkConst ``Nat.shiftRight) x (nat n)
def band (x : Expr) (n : Nat) := mkApp2 (mkConst ``Nat.land) x (nat n)
def mass (x : Expr) (n : Nat) := mkApp2 (mkConst ``Nat.mod) x (nat (2^n-1))
def plus := mkApp2 (mkConst ``Nat.add)
def times := mkApp2 (mkConst ``Nat.mul)
def below := mkApp2 (mkConst ``Nat.ble)
def both := mkApp2 (mkConst ``Bool.and)

def parity (w n k : Nat) (x : Expr) :=
  band (down x k) (Lanes.tiles (w*2) n (2^w-1))

def mirror (z : Expr) := Id.run do
  let mut v := z
  for i in [:8] do
    let d := 80 * (2^i)
    let n := 2^(7-i)
    v := plus (parity d n d v) (up (parity d n 0 v) d)
  return down v 6720

def raw (x y : Expr) := band (down (times x y) (160*85)) (2^160-1)

def dot (x y : Expr) :=
  plus (raw (parity 80 86 0 x) (parity 80 86 80 y))
    (raw (parity 80 86 80 x) (parity 80 86 0 y))

def entry (u i j : Nat) (a x y t : Expr) :=
  let h := band (down (mkBVar 0) (80*(182*i+j))) (2^80-1)
  let succ := plus (dot x t) (times (nat 172) (times a a))
  let pred := times a (plus (mass x 80) (mass y 80))
  let part := fun h q => plus (times (times (nat 200000) h) (nat u)) (times (nat 400040000000) q)
  let d := divis u
  let factor := nat 70368744177664
  let p := plus (times (plus (part h succ) (nat (diag u i j))) factor) (nat ((2^63)*d))
  let n := times (part a pred) factor
  mkApp2 (mkConst ``Nat.div) (mkApp2 (mkConst ``Nat.sub) p n) (nat d)

def pairTy := mkApp2 (mkConst ``Prod [.zero,.zero]) nTy (mkConst ``Bool)
def pair (n b : Expr) := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nTy (mkConst ``Bool) n b
def lam (body : Expr) :=
  mkLambda `p .default nTy (mkLambda `z .default nTy body)

def build (tag : String) (f : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let u := units f
  let a := times (nat bias) (mass (mkBVar 1) 32)
  let x := (Array.range 10).map fun i => band (down (mkBVar 0) (80*(182*i+10))) (2^(80*172)-1)
  let y := x.map mirror
  let mut w := nat 0
  let mut b := bool true
  for k in [:100] do
    let i := 9-k/10
    let j := 9-k%10
    let v := entry u i j a x[i]! x[j]! y[j]!
    w := plus v (up w 64)
    b := both (both (below v (nat (2^64-1))) (below (nat 1) v)) b
  let name := roundName tag
  let ty := natTo (natTo pairTy)
  define name ty (lam (pair w b))
  let e := mkApp3 (mkConst ``entries) (nat f) (mkBVar 1) (mkBVar 0)
  let term := lam (mkApp4 (mkConst ``Dense.assemble) (nat 64) e (nat 100) (nat 0))
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name) term
  prove (name ++ `ok) goal (refl ty (mkConst name))
  IO.println s!"window {tag} symbolic assembly checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def verify (tag : String) (f s k : Nat) (pf : Name) : CoreM Value := do
  let row := payload (candidates tag) k
  let w := mkConst row
  let p ← readDefinition (Name.num (prices tag) k)
  let parts := mkConst (partName tag)
  let ps := mkConst (prices tag)
  let g := programName tag
  let r := roundName tag
  let pr := mkAppN (mkConst ``packedRow) #[nat f,nat s,parts,ps,nat k,w,
    mkConst g,mkConst (g ++ `ok),mkConst r,mkConst (r ++ `ok),p,refl nTy p,trueRefl,
    refl pairTy (pair w (bool true))]
  let ty := mkApp6 (mkConst ``FormRow) (nat f) (nat s) parts ps (nat k) w
  prove pf ty pr
  return ⟨w,mkConst pf⟩

def replay (tag : String) (r s f : Nat) : CoreM Unit := do
  let s ← priceWidth tag s
  let t ← IO.monoMsNow
  blocks tag s
  build tag f
  let name := candidates tag
  let parts := mkConst (partName tag)
  let ps := mkConst (prices tag)
  let pr := mkApp4 (mkConst ``FormRow) (nat f) (nat s) parts ps
  let mut values := #[]
  let mut empty : Option Nat := none
  for k in [:r] do
    let cell := payload name k
    let zero := (← readRaw (← readDefinition (Name.num (prices tag) k))) == 0
    if let some i := (if zero then empty else none) then
      let old := payload name i
      let w := mkConst cell
      let h := mkAppN (mkConst ``sameRow) #[nat f,nat s,parts,ps,nat i,nat k,mkConst old,w,
        mkConst (old ++ `ok),refl nTy (nat 0),refl nTy w]
      prove (cell ++ `ok) (mkApp2 pr (nat k) w) h
      values := values.push (reference cell)
    else
      let out ← verify tag f s k (cell ++ `ok)
      values := values.push out
      if zero then empty := some k
    if k == 0 || k%100 == 99 then
      IO.println s!"window {tag}: {k+1}/{r} forms in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let combined ← assemble nTy pr values 0 0 r
  let spec := mkApp5 (mkConst ``Index.Segment) nTy pr (nat 0) (nat r) (mkConst (name ++ `words))
  prove (name ++ `words ++ `ok) spec combined.proof
  IO.println s!"window {tag}: {r} forms checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end Generation.Round
end TrackBatch.Forms
