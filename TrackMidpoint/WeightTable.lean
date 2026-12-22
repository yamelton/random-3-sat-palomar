module
public import SatGrid
import all SatGrid
public import Lean
@[expose] public section


/-! Exact fixed-point interval tables on the frequency mesh. Each positive
column is checked by conversion against the original `wt` recurrence.
The remaining columns follow from symmetry of the absolute frequencies. -/
namespace TrackMidpoint.WeightTable
open ThreeSat ThreeSat.Weights ThreeSat.Enclosure

def entry (a : Bool) (N k j : Nat) : Box :=
  let x := Box.rat (mag (1+2*(k : Int))) (2*N)
  (if a then top x j else rho x j).div N

def column (a : Bool) (N k J : Nat) :=
  (List.range J).map (entry a N k)

theorem read (a : Bool) (N k J : Nat) (xs : List Box)
    (h : column a N k J = xs) (i : Nat) (v : Box)
    (hi : Nat.ble (i+1) J = true) (hv : xs[i]? = some v) :
    wt a N (i,Int.ofNat k) = v := by
  rw [Nat.ble_eq] at hi
  rw [← h,column,List.getElem?_map,List.getElem?_eq_getElem
    (by rw [List.length_range]; exact hi),List.getElem_range,Option.map_some,
    Option.some.injEq] at hv
  exact hv

theorem reflect (a : Bool) (N j : Nat) (k : Int) :
    wt a N (j,-1-k) = wt a N (j,k) := by
  have he : mag (1+2*(-1-k)) = mag (1+2*k) := by
    unfold mag
    rw [show 1+2*(-1-k) = -(1+2*k) by omega,Int.neg_neg,Int.max_comm]
  simp only [wt,he]

theorem negative (a : Bool) (N j k : Nat) (v : Box)
    (h : wt a N (j,Int.ofNat k) = v) :
    wt a N (j,Int.negSucc k) = v := by
  rw [show Int.negSucc k = -1-(k:Int) by omega, reflect]
  exact h

open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def type0 := Level.succ .zero
def boxTy := mkConst `ThreeSat.Enclosure.Box
def listTy := mkApp (mkConst `List [.zero]) boxTy
def refl (ty x : Expr) := mkApp2 (mkConst `Eq.refl [type0]) ty x
def reflTrue := refl (mkConst `Bool) (mkConst `Bool.true)
def eq (ty x y : Expr) := mkApp3 (mkConst `Eq [type0]) ty x y
def bool (x : Bool) := mkConst (if x then `Bool.true else `Bool.false)
def int (i : Int) := match i with
  | .ofNat n => mkApp (mkConst `Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst `Int.negSucc) (mkRawNatLit n)
def box (v : Box) := mkApp2 (mkConst `ThreeSat.Enclosure.Box.mk) (int v.mid) (int v.err)
def cell (a : Bool) (N j : Nat) (k : Int) :=
  let pair := mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Nat) (mkConst `Int)
    (mkRawNatLit j) (int k)
  mkApp3 (mkConst `ThreeSat.Weights.wt) (bool a) (mkRawNatLit N) pair
def columnName (a : Bool) (N k : Nat) : Name :=
  Name.num (Name.num (if a then `TrackMidpoint.trueColumn else `TrackMidpoint.falseColumn) N) k
def valueName (a : Bool) (N j k : Nat) := Name.num (columnName a N k) j
def proof (a : Bool) (N j : Nat) (k : Int) : Expr :=
  match k with
  | .ofNat m => mkConst (valueName a N j m)
  | .negSucc m => mkApp6 (mkConst `TrackMidpoint.WeightTable.negative) (bool a)
      (mkRawNatLit N) (mkRawNatLit j) (mkRawNatLit m) (box (entry a N m j))
      (mkConst (valueName a N j m))

def assertEq (name : Name) (ty lhs rhs pr : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name,levelParams:=[],type:=eq ty lhs rhs,value:=pr})

def certify (a : Bool) (N J k : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let name := columnName a N k
  let lhs := mkApp4 (mkConst `TrackMidpoint.WeightTable.column) (bool a)
    (mkRawNatLit N) (mkRawNatLit k) (mkRawNatLit J)
  let values := (Array.range J).map (fun i => box (entry a N k i))
  let xs := values.foldr (fun v t => mkApp3 (mkConst `List.cons [.zero]) boxTy v t)
    (mkApp (mkConst `List.nil [.zero]) boxTy)
  assertEq name listTy lhs xs (refl listTy xs)
  let tc ← IO.monoMsNow
  let readExpr := mkApp6 (mkConst `TrackMidpoint.WeightTable.read) (bool a)
    (mkRawNatLit N) (mkRawNatLit k) (mkRawNatLit J) xs (mkConst name)
  let optionTy := mkApp (mkConst `Option [.zero]) boxTy
  for i in [0:J] do
    let some v := values[i]? | throwError "invalid row"
    let get := refl optionTy (mkApp2 (mkConst `Option.some [.zero]) boxTy v)
    let pr := mkApp4 readExpr (mkRawNatLit i) v reflTrue get
    assertEq (valueName a N i k) boxTy (cell a N i (Int.ofNat k)) v pr
  IO.println s!"{name} checked {J} entries in {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
  (← IO.getStdout).flush

def generate (N J first stop : Nat) : CoreM Unit := do
  for k in [first:stop] do
    certify false N J k
    certify true N J k

end TrackMidpoint.WeightTable
