module
public import TrackBatch.TallAssembly
import all TrackBatch.TallAssembly
@[expose] public section


/-! Generate candidates by streaming over the already certified numerical
weights and small-side vectors. Every generated equality is checked by
ordinary definitional equality in the Lean kernel. -/
namespace TrackBatch.Tall.Generation
open Lean Index.Build Radix Lanes ThreeSat ThreeSat.Discount

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def mat := mkConst WeightRows.Generation.name
def tableName := `TrackBatch.Tall.weights
def rowsName := tableName ++ `rows
def sumName := tableName ++ `sum
def colsName := tableName ++ `cols
def colName (j : Nat) := Name.num colsName j

def nTy := mkConst ``Nat
def dTy := mkConst ``Data
def cTy := mkConst ``Cell
def listTy (t : Expr) := mkApp (mkConst ``List [.zero]) t
def nil (t : Expr) := mkApp (mkConst ``List.nil [.zero]) t
def cons (t x l : Expr) := mkApp3 (mkConst ``List.cons [.zero]) t x l

def refl (ty x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x

def transpose (len := G) : CoreM Unit := do
  let t ← IO.monoMsNow
  let mut xs := nil dTy
  let mut vs := #[]
  let mut total := 0
  for i in [:G] do
    let entry := WeightRows.Generation.rowName i
    let x ← Weighted.Generation.read entry
    total := (total <<< 128)+x.total
    vs := vs.push x.word
    xs := cons dTy (mkConst entry) xs
  define rowsName (listTy dTy) xs
  define sumName nTy (nat total)
  let data := mkConst rowsName
  let spec := mkApp (mkConst ``Column) data
  let mut columns := #[]
  let mut entries := nil cTy
  for k in [:len] do
    let j := len-1-k
    let mut z := 0
    for w in vs do
      z := (z<<<128)+lane 96 w j
    let name := colName j
    let ref ← Index.Build.certified name nTy (mkApp spec (nat j)) (nat z) (refl nTy (nat z))
    columns := columns.push ref
    let cell := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nTy nTy (nat (mirror j)) ref.data
    entries := cons cTy cell entries
    if k == 0 || k%200 == 199 then
      IO.println s!"transpose {k+1}/{len} at {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let cs ← table colsName nTy spec columns.reverse
  if len == G then
    let M := mkConst tableName
    let u := mkConst sumName
    let ht := mkApp3 (mkConst ``Transposed) mat M u
    let pf := mkAppN (mkConst ``Tall.certified) #[mat,M,u,data,cs.data,
      refl (listTy dTy) data,cs.proof,refl (mkConst ``Tape) M,refl nTy u]
    define tableName (mkConst ``Tape) entries
    prove (tableName ++ `ok) ht pf
  IO.println s!"transpose {len} columns verified in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def applyMatrix (X : Array Nat) (t : Nat) (y : Data) : Data := Id.run do
  let mut z := 0
  let mut s := y.word
  for i in [:G] do
    let a := s &&& (2^96-1)
    z := z+a*X[mirror i]!
    s := s>>>96
  let q := z + tiles 128 G (Weighted.bias*65536) - Slices.bias*t
  let w := pick 128 G 16 112 q
  return ⟨w,Wide.mass 128 w⟩

def solve (b c : Bool) (lo hi : Nat) (cols := 22) : CoreM Unit := do
  let t ← IO.monoMsNow
  let X ← (Array.range G).mapM fun j => do readRaw (← readDefinition (colName j))
  let s ← readRaw (← readDefinition sumName)
  let input := Weighted.Generation.source b c
  let spec := Weighted.Generation.spec b c
  for m in [lo:hi] do
    let mut vs := #[]
    for n in [:cols] do
      let y ← Weighted.Generation.read (Slices.Generation.cellName false b c m n)
      let d := Slices.Generation.dataExpr (applyMatrix X s y)
      let e := mkAppN (mkConst ``checked) #[mat,mkConst tableName,mkConst sumName,
        mkConst ``WeightRows.proposed,bool b,bool c,input,nat m,nat n,d,
        mkConst (WeightRows.Generation.name ++ `ok),mkConst (tableName ++ `ok),
        mkConst (Slices.Generation.familyName false b c ++ `ok),trueRefl,trueRefl,trueRefl]
      let v ← Index.Build.certified (Weighted.Generation.cellName b c m n) dTy (mkApp2 spec (nat m) (nat n)) d e
      vs := vs.push v
      if m == lo && n == 0 then
        IO.println s!"first V({b},{c})[{m},{n}] verified in {(← IO.monoMsNow)-t} ms"
        (← IO.getStdout).flush
    let _ ← table (Weighted.Generation.lineName b c m) (mkConst ``Data) (mkApp spec (nat m)) vs
    IO.println s!"V({b},{c})[{m},0..{cols}) complete at {(← IO.monoMsNow)-t} ms"
    (← IO.getStdout).flush

end TrackBatch.Tall.Generation
