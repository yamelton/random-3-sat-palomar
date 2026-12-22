module
public import TrackBatch.ColumnLines
import all TrackBatch.ColumnLines
public import TrackBatch.ColumnCorrect
import all TrackBatch.ColumnCorrect
public import TrackBatch.ColumnGenBase
import all TrackBatch.ColumnGenBase
public import TrackBatch.Weights
import all TrackBatch.Weights
@[expose] public section


/-! Generate a sequence of typed declarations. Each certificate has an
independent small normalization check. The untrusted proposal and any
interpreter results are solely witnesses to those checks. -/
namespace TrackBatch.Columns.Generation
open Lean ThreeSat TrackMidpoint.WeightTable

def rowExpr (v : Row) : Expr :=
  mkApp4 (mkConst ``Row.mk) (mkRawNatLit v.xR) (mkRawNatLit v.xI)
    (mkRawNatLit v.yR) (mkRawNatLit v.yI)
def radiiExpr (v : Radii) : Expr := mkApp2 (mkConst ``Radii.mk)
  (mkRawNatLit v.r) (mkRawNatLit v.i)
def key (j : Nat) (k : Int) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Int)
    (mkRawNatLit j) (int k)

def marker (a : Bool) (j : Nat) : String := s!"{if a then "A" else "B"}{j}"
def rowsName (a : Bool) (j : Nat) := Name.str `TrackBatch.Columns s!"rows{marker a j}"
def lineName (a : Bool) (j : Nat) := Name.str `TrackBatch.Columns s!"line{marker a j}"

def certify (a : Bool) (j i : Nat) : CoreM (Expr × Expr) := do
  let k := (i:Int)-180
  let w := Weights.wt a 20 (j,k)
  let (r,e) := proposeRow a (j,k) w
  let p := key j k
  let re := rowExpr r
  let ee := radiiExpr e
  let we := box w
  let check := mkApp5 (mkConst ``rowOK) (bool a) p we re ee
  let name := Name.num (lineName a j) i
  assertEq name (mkConst ``Bool) check (mkConst ``Bool.true) reflTrue
  let pr := mkApp7 (mkConst ``rowOK_sound) (bool a) p we re ee (proof a 20 j k) (mkConst name)
  return (re,pr)

def generate (a : Bool) (j : Nat) (start := 0) (n := 360) : CoreM Unit := do
  let t ← IO.monoMsNow
  let b := bool a
  let y := mkRawNatLit j
  let ty := mkConst ``Row
  let mut rs := mkApp (mkConst ``List.nil [.zero]) ty
  let mut h := mkApp3 (mkConst ``emptyLine) b y (mkRawNatLit (start+n))
  for l in [:n] do
    let i := start+n-1-l
    let (r,p) ← certify a j i
    h := mkApp8 (mkConst ``consLine) b y (mkRawNatLit i) (mkRawNatLit l) r rs p h
    rs := mkApp3 (mkConst ``List.cons [.zero]) ty r rs
  let rn := rowsName a j
  addDecl (.defnDecl {
    name:=rn,levelParams:=[],type:=mkApp (mkConst ``List [.zero]) ty,
    value:=rs,hints:=.regular 1,safety:=.safe})
  let statement := mkApp5 (mkConst ``Line) b y (mkRawNatLit start) (mkRawNatLit n) (mkConst rn)
  addDecl (.thmDecl {name:=lineName a j,levelParams:=[],type:=statement,value:=h})
  IO.println s!"{marker a j} ({n} rows) checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end TrackBatch.Columns.Generation
