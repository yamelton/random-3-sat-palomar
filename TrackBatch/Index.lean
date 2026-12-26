module
public import TrackBatch.CertificateWord
public import Lean
@[expose] public section


/-! Indexed checked data, stored in a balanced binary tree of closures.
Each leaf has its own proof. Only the path to one leaf is reduced when
the data are used by another kernel calculation. -/
namespace TrackBatch.Index

def Segment {α : Type} (P : Nat → α → Prop) (i n : Nat) (f : Nat → α) : Prop :=
  ∀ j, i ≤ j → j < i+n → P j (f j)

def fixed {α : Type} (x : α) (_ : Nat) := x

def branch {α : Type} (k : Nat) (left right : Nat → α) (j : Nat) :=
  bif Nat.ble k j then right j else left j

theorem leaf {α : Type} (P : Nat → α → Prop) (i : Nat) (x : α) (h : P i x) :
    Segment P i 1 (fixed x) := by
  intro j hj hk
  obtain rfl : j = i := by omega
  exact h

theorem link {α : Type} (P : Nat → α → Prop) (i m n : Nat) (f g : Nat → α)
    (h : Segment P i m f) (k : Segment P (i+m) n g) :
    Segment P i (m+n) (branch (i+m) f g) := by
  intro j hj hu
  rw [branch]
  cases hb : Nat.ble (i+m) j with
  | false =>
    have : ¬ i+m ≤ j := fun h => Bool.false_ne_true (hb.symm.trans (Nat.ble_eq_true_of_le h))
    exact h j hj (by omega)
  | true => exact k j (Nat.le_of_ble_eq_true hb) (by omega)

theorem atIndex {α : Type} {P : Nat → α → Prop} {n : Nat} {f : Nat → α}
    (h : Segment P 0 n f) (i : Nat) (hi : i < n) :
    P i (f i) := h i (Nat.zero_le _) (by omega)

namespace Build
open Lean

structure Value where
  data : Expr
  proof : Expr

def nat := mkRawNatLit
def wordExpr := TrackBatch.CertificateWord.encode
def bool (x : Bool) := mkConst (if x then ``Bool.true else ``Bool.false)
def trueRefl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (bool true)
def natTo (ty : Expr) := Expr.forallE .anonymous (mkConst ``Nat) ty .default

def define (name : Name) (ty body : Expr) : CoreM Unit :=
  addDecl (.defnDecl {name,levelParams:=[],type:=ty,value:=body,hints:=.regular 1,safety:=.safe})

def prove (name : Name) (ty pr : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name,levelParams:=[],type:=ty,value:=pr})

def certified (name : Name) (ty P x pr : Expr) : CoreM Value := do
  define name ty x
  let pf := name ++ `ok
  prove pf (mkApp P (mkConst name)) pr
  return ⟨mkConst name,mkConst pf⟩

/-- At each block root, check the leaf proofs together so that kernel
reduction can reuse the constant parts of their inputs. The tree and its
segment predicate are the same for every block size, including zero. -/
partial def segments (label : Name) (size : Nat) (ty P : Expr) (xs : Array Value) (start lo len : Nat) : CoreM Value := do
  if len == 0 then throwError "empty input segment"
  let i := nat (start+lo)
  if len ≤ size then
    let v ← segments label 0 ty P xs start lo len
    let key := Name.num label (start+lo)
    let goal := mkApp5 (mkConst ``Segment) ty P i (nat len) v.data
    prove key goal v.proof
    return ⟨v.data,mkConst key⟩
  if len == 1 then
    let some v := xs[lo]? | throwError "invalid segment index {lo}"
    let data := mkApp2 (mkConst ``fixed) ty v.data
    let proof := mkApp5 (mkConst ``leaf) ty P i v.data v.proof
    return ⟨data,proof⟩
  let m := len/2
  let x ← segments label size ty P xs start lo m
  let y ← segments label size ty P xs start (lo+m) (len-m)
  let data := mkApp4 (mkConst ``branch) ty (nat (start+lo+m)) x.data y.data
  let proof := mkAppN (mkConst ``link) #[ty,P,i,nat m,nat (len-m),x.data,y.data,x.proof,y.proof]
  return ⟨data,proof⟩

def assemble (ty P : Expr) (xs : Array Value) (start lo len : Nat) : CoreM Value :=
  segments .anonymous 0 ty P xs start lo len

def blockTable (name : Name) (ty P : Expr) (xs : Array Value) (size : Nat) : CoreM Value := do
  let v ← segments (name ++ `blocks) size ty P xs 0 0 xs.size
  let spec := mkApp4 (mkConst ``Segment) ty P (nat 0) (nat xs.size)
  certified name (natTo ty) spec v.data v.proof

def table (name : Name) (ty P : Expr) (xs : Array Value) (start := 0) : CoreM Value := do
  let v ← assemble ty P xs start 0 xs.size
  let spec := mkApp4 (mkConst ``Segment) ty P (nat start) (nat xs.size)
  return ← certified name (natTo ty) spec v.data v.proof

def reference (name : Name) : Value := ⟨mkConst name,mkConst (name ++ `ok)⟩

def readRaw (e : Expr) : CoreM Nat :=
  TrackBatch.CertificateWord.read e

def readDefinition (name : Name) : CoreM Expr := do
  let .defnInfo d ← getConstInfo name | throwError "expected definition {name}"
  return d.value

end Build

end TrackBatch.Index
