module
public import TrackTint.Generate
import all TrackTint.Generate
@[expose] public section


/-! A balanced selector for a checked list of packed coefficients.
Conversion verifies equality of the entire list before using it. -/
namespace TrackTint

theorem lookup_eq (xs : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : (List.range n).map f = xs) (i : ℕ) (hi : i < n) :
    f i = read xs i := by
  rw [← h,read,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi),
    List.getElem_range]
  rfl

def Matrix (p : ℕ → ℕ → Bool) (K J : ℕ) : Prop := ∀ j < J, All (p j) K

theorem empty (p : ℕ → ℕ → Bool) (K : ℕ) : Matrix p K 0 :=
  fun i h => (Nat.not_lt_zero i h).elim

theorem extend (p : ℕ → ℕ → Bool) (K J : ℕ) (h : Matrix p K J) (e : All (p J) K) :
    Matrix p K (J+1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
  · exact h i hi
  · exact e

namespace Build
open Lean

def selector (xs : Name) (i : Expr) : Nat → Nat → Nat → Expr
  | 0,start,_ => mkConst (.num xs start)
  | fuel+1,start,n =>
    if n < 2 then mkConst (.num xs start) else
    let m := n/2
    let test := mkApp2 (mkConst ``Nat.ble) i (mkRawNatLit (start+m-1))
    mkApp4 (mkConst ``cond [.succ .zero]) (mkConst ``Nat) test
      (selector xs i fuel start m) (selector xs i fuel (start+m) (n-m))

def index (xs f ok : Name) (n : Nat) : CoreM Unit := do
  let nt := mkConst ``Nat
  let n' := mkRawNatLit n
  let ty := mkForall `i .default nt nt
  let body := mkLambda `i .default nt (selector xs (mkBVar 0) 16 0 n)
  addDecl (.defnDecl {
    name:=f,levelParams:=[],type:=ty,value:=body,hints:=.regular 24,safety:=.safe})
  let listTy := mkApp (mkConst ``List [.zero]) nt
  let mapped := mkApp4 (mkConst ``List.map [.zero,.zero]) nt nt (mkConst f)
    (mkApp (mkConst ``List.range) n')
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) listTy mapped (mkConst xs)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) listTy (mkConst xs)
  let recEq := ok ++ `map
  addDecl (.thmDecl {name:=recEq,levelParams:=[],type:=eq,value:=refl})
  let val := mkApp4 (mkConst ``TrackTint.lookup_eq) (mkConst xs) (mkConst f) n' (mkConst recEq)
  let t1 := mkApp (mkConst f) (mkBVar 1)
  let t2 := mkApp2 (mkConst ``TrackTint.read) (mkConst xs) (mkBVar 1)
  let e := mkApp3 (mkConst ``Eq [.succ .zero]) nt t1 t2
  let lt := mkApp2 (mkConst ``Nat.lt) (mkBVar 0) n'
  let all := mkForall `i .default nt (mkForall `hi .default lt e)
  addDecl (.thmDecl {name:=ok,levelParams:=[],type:=all,value:=val})

def matrix (pr : Name) (p : Expr) (J K block : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let k := mkRawNatLit K
  let mut h := mkApp2 (mkConst ``TrackTint.empty) p k
  for i in [0:J] do
    let q := Name.num pr i
    let j := mkRawNatLit i
    prove q (mkApp p j) K block
    h := mkApp5 (mkConst ``TrackTint.extend) p k j h (mkConst q)
  let ty := mkApp3 (mkConst ``TrackTint.Matrix) p k (mkRawNatLit J)
  addDecl (.thmDecl {name:=pr,levelParams:=[],type:=ty,value:=h})
  IO.println s!"Checked {J} × {K} entries in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-hb} raw heartbeats."

end Build
end TrackTint
