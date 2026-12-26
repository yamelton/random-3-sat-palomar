module
public import TrackBatch.SliceCheck
import all TrackBatch.SliceCheck
public import TrackBatch.ColumnGenerator
import all TrackBatch.ColumnGenerator
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Compact, independently checked certificates for one block of
the source or target slice matrix. The generation loop is untrusted. -/
namespace TrackBatch.Slices.Generation
open TrackBatch.Columns TrackBatch.Radix TrackBatch.Index
open ThreeSat ThreeSat.Batch Lean Build

def tag (a : Bool) := if a then "A" else "B"
def gridName (a : Bool) := Name.str `TrackBatch.Slices ("grid" ++ tag a)
def gridOK (a : Bool) := Name.str `TrackBatch.Slices ("gridOK" ++ tag a)
def indexedName (a : Bool) := Name.str `TrackBatch.Columns ("indexed" ++ tag a)
def tableName (a : Bool) := Name.str `TrackBatch.Columns ("table" ++ tag a)
def rawRows (a : Bool) (j : Nat) := Columns.Generation.rowsName a j
def typ := mkConst ``Data
def listType (ty : Expr) := mkApp (mkConst ``List [.zero]) ty
def cons (ty x xs : Expr) := mkApp3 (mkConst ``List.cons [.zero]) ty x xs
def nil (ty : Expr) := mkApp (mkConst ``List.nil [.zero]) ty
def rowTy := mkConst ``Row
def rowsTy := listType rowTy
def gridTy := listType (listType rowsTy)

theorem reindexed (a : Bool) (x : List (List Row)) (y : Blocks) (h : Indexed a x)
    (e : x = y.flatten) : Indexed a y.flatten := e ▸ h

def rawArray (e : Expr) : CoreM (Array Expr) := do
  let mut ret := #[]
  let mut xs := e
  while xs.isAppOfArity ``List.cons 3 do
    ret := ret.push xs.appFn!.appArg!
    xs := xs.appArg!
  unless xs.isAppOfArity ``List.nil 1 do throwError "expected literal list"
  return ret

def makeGrid (a : Bool) : CoreM Unit := do
  let mut grid := nil (listType rowsTy)
  for i in [:21] do
    let j := 20-i
    let name := rawRows a j
    let rows ← readDefinition name
    let mut group := nil rowsTy
    if j < 8 then
      for r in (← rawArray rows).reverse do
        group := cons rowsTy (cons rowTy r (nil rowTy)) group
    else group := cons rowsTy (mkConst name) group
    grid := cons (listType rowsTy) group grid
  define (gridName a) gridTy grid
  let x := mkConst (tableName a)
  let y := mkConst (gridName a)
  let flat := mkApp2 (mkConst ``List.flatten [.zero]) rowsTy y
  let e := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (listType rowsTy) x
  let h := mkApp5 (mkConst ``reindexed) (bool a) x y (mkConst (indexedName a)) e
  prove (gridOK a) (mkApp2 (mkConst ``Indexed) (bool a) flat) h

def readRow (e : Expr) : CoreM Row := do
  let #[a,b,c,d] := e.getAppArgs | throwError "expected row"
  return ⟨← readRaw a,← readRaw b,← readRaw c,← readRaw d⟩

abbrev Stream := Array (Array Row)

def stream (a : Bool) : CoreM Stream := do
  let mut out := #[]
  for j in [:21] do
    let xs ← rawArray (← readDefinition (rawRows a j))
    unless xs.size == 360 do throwError "expected 360 samples"
    out := out.push (← xs.mapM readRow)
  return out

def shift (x n : Nat) := (x + bias*divisor - coeff*n) >>> 215

def predict (a b c : Bool) (m n : Nat) (xs : Stream) : Data := Id.run do
  let w := width a
  let mut total := 0
  let mut z := 0
  let mut l := 0
  for j in [:xs.size] do
    let ys := xs[j]!
    if j < 8 then
      for r in ys do
        let d := shift (piece b c m n r) 1
        z := if a then z + (d <<< (w*l)) else (z <<< w) + d
        total := total+d
        l := l+1
    else
      let mut s := 0
      for r in ys do
        s := s + piece b c m n r
      let d := shift s ys.size
      z := if a then z + (d <<< (w*l)) else (z <<< w) + d
      total := total+d
      l := l+1
  return ⟨z,total⟩

def digitString (b : Bool) := if b then "1" else "0"
def title (a b c : Bool) := tag a ++ digitString b ++ digitString c
def familyName (a b c : Bool) := Name.str `TrackBatch.Slices ("family" ++ title a b c)
def lineName (a b c : Bool) (m : Nat) := Name.num (familyName a b c) m
def cellName (a b c : Bool) (m n : Nat) := Name.num (lineName a b c m) n
def side (a b c : Bool) := mkApp3 (mkConst ``Side) (bool a) (bool b) (bool c)

/-- The weighted output uses the 2^51 bias of TrackBatch.Weighted.
The reconstructed word is compared in full even if this bias changes. -/
def dataExpr (z : Data) :=
  mkApp2 (mkConst ``Data.mk)
    (CertificateWord.lanes 128 ThreeSat.Discount.G (1 <<< 51) z.word [3,2]) (nat z.total)

/-- Restore the common 48-bit bias after unfolding a slice. -/
def sliceExpr (a : Bool) (z : Data) :=
  mkApp2 (mkConst ``Data.mk)
    (CertificateWord.lanes (width a) ThreeSat.Discount.G bias z.word
      (if a then [5,4,3,2] else [4,3,2])) (nat z.total)

def entry (a b c : Bool) (m n : Nat) (xs : Stream) : CoreM Value := do
  let z := predict a b c m n xs
  let data := sliceExpr a z
  let name := cellName a b c m n
  let pr := mkAppN (mkConst ``checked_sound)
    #[bool a,bool b,bool c,nat m,nat n,mkConst (gridName a),data,mkConst (gridOK a),
      trueRefl,trueRefl,trueRefl]
  return ← certified name typ (mkApp2 (side a b c) (nat m) (nat n)) data pr

def generate (a b c : Bool) (first stop : Nat) (cols := 0) : CoreM Unit := do
  let xs ← stream a
  let count := if cols == 0 then orders a else cols
  for m in [first:stop] do
    let t ← IO.monoMsNow
    let values ← (Array.range count).mapM fun n => entry a b c m n xs
    let _ ← table (lineName a b c m) typ (mkApp (side a b c) (nat m)) values
    let dt := (← IO.monoMsNow)-t
    IO.println s!"{title a b c} row {m}: {count} vectors in {dt} ms, {dt/count} ms/vector"
    (← IO.getStdout).flush

def finish (a b c : Bool) : CoreM Unit := do
  let arity := orders a
  let spec := mkLambda `m .default (mkConst ``Nat)
    (mkApp4 (mkConst ``Segment) typ (mkApp (side a b c) (mkBVar 0)) (nat 0) (nat arity))
  let xs := (Array.range arity).map fun i => reference (lineName a b c i)
  let _ ← table (familyName a b c) (natTo typ) spec xs
  pure ()

end TrackBatch.Slices.Generation
