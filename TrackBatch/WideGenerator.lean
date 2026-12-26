module
public import TrackBatch.WideGenBase
import all TrackBatch.WideGenBase
public import TrackBatch.SliceGenerator
import all TrackBatch.SliceGenerator
@[expose] public section


/-! Numeric witnesses are produced by the Lean interpreter. Every
check is a separate theorem declaration verified by kernel conversion.
Rows are split by mode to bound the space used by the conversion cache. -/
namespace TrackBatch.Wide.Generation
open Lean Index.Build Slices.Generation Slices Radix ThreeSat.Batch ThreeSat.Discount

abbrev BatchRows := Array (Array (Array (Array Wide.Ext)))

def extTy := mkConst ``Wide.Ext
def groupTy := listType (listType extTy)
def sourceTy := listType groupTy
def packTy := mkConst ``Packets.Pack
def packsTy := listType packTy

def gridTitle (a c : Bool) := Name.str `TrackBatch.Wide ("grid" ++ tag a ++ digitString c)
def partName (a c : Bool) (j : Nat) := Name.num (gridTitle a c) j
def packetName (a b c : Bool) (m : Nat) := lineName a b c m ++ `packets
def stripName (a b c : Bool) (m j : Nat) := Name.num (packetName a b c m) j
def exprOf (x : Wide.Ext) := mkApp2 (mkConst ``Wide.Ext.mk)
  (Columns.Generation.rowExpr x.r) (nat x.y)

def literal {α : Type} (ty : Expr) (f : α → Expr) (xs : Array α) : Expr :=
  xs.foldr (fun x z => cons ty (f x) z) (nil ty)

def append (t u v : Expr) := mkApp3 (mkConst ``List.append [.zero]) t u v

def eqTrue (e : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) e (bool true)

def input (a c : Bool) : CoreM BatchRows := do
  let src ← stream a
  let mut out := #[]
  for j in [:21] do
    let es := src[j]!.map (fun r => Wide.Ext.mk r (expanded a c r))
    let groups := if j < 8 then
      (Array.range 90).map fun i => (es.extract (4*i) (4*i+4)).map (fun x => #[x])
      else #[#[es]]
    out := out.push groups
  return out

def makeGrid (a c : Bool) : CoreM Unit := do
  let t ← IO.monoMsNow
  let xs ← input a c
  let mut all := nil groupTy
  let mut ok := trueRefl
  for i in [:21] do
    let j := 20-i
    let part := partName a c j
    let desc := literal groupTy
      (literal (listType extTy) (literal extTy exprOf)) xs[j]!
    define part sourceTy desc
    let y := mkConst part
    let test := mkApp3 (mkConst ``testGrid) (bool a) (bool c) y
    prove (part ++ `ok) (eqTrue test) trueRefl
    ok := mkApp6 (mkConst ``joinGrid) (bool a) (bool c) y all (mkConst (part ++ `ok)) ok
    all := append groupTy y all
    if i % 5 == 4 then
      IO.println s!"{gridTitle a c} checked {i+1}/21 in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let x := gridTitle a c
  define x sourceTy all
  let table := mkConst (tableName a)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (listType rowsTy) table
  let pr := mkApp7 (mkConst ``ready) (bool a) (bool c) (mkConst x) table
    (mkConst (indexedName a)) refl ok
  prove (x ++ `ok) (mkApp3 (mkConst ``Ready) (bool a) (bool c) (mkConst x)) pr
  IO.println s!"{x} checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def predictedGroup (a b : Bool) (m : Nat) (rs : Array (Array Wide.Ext)) : Packets.Pack :=
  rs.foldr (fun row rest =>
    let pieces := row.foldl (fun u e => u+packedPiece (orders a) b m e) 0
    let value := centerWords (orders a) pieces row.size
    Packets.cat (!a) (width a) (Packets.unit value) rest) ⟨0,0⟩

def packExpr (d : Packets.Pack) := mkApp2 (mkConst ``Packets.Pack.mk) (nat d.len) (wordExpr d.word)

def packets (a b c : Bool) (m : Nat) (xs : BatchRows) : CoreM (Array Packets.Pack) := do
  let mut all := nil packTy
  let mut src := nil groupTy
  let mut ok := trueRefl
  let mut out := #[]
  for i in [:21] do
    let j := 20-i
    let strip := stripName a b c m j
    let zs := xs[j]!.map (predictedGroup a b m)
    out := zs ++ out
    define strip packsTy (literal packTy packExpr zs)
    let y := mkConst (partName a c j)
    let z := mkConst strip
    let test := mkApp5 (mkConst ``testPacks) (bool a) (bool b) (nat m) y z
    prove (strip ++ `ok) (eqTrue test) trueRefl
    ok := mkAppN (mkConst ``joinPacks)
      #[bool a,bool b,nat m,y,src,z,all,mkConst (strip ++ `ok),ok]
    all := append packTy z all
    src := append groupTy y src
  let p := packetName a b c m
  let g := gridTitle a c
  define p packsTy all
  let args := #[bool a,bool b,bool c,nat m,mkConst g,mkConst p]
  let pr := mkAppN (mkConst ``issued) (args ++ #[mkConst (g ++ `ok),trueRefl,ok])
  prove (p ++ `ok) (mkAppN (mkConst ``Issued) args) pr
  return out

def vector (a : Bool) (n : Nat) (xs : Array Packets.Pack) : Data :=
  let w := width a
  let d := xs.foldr (fun v z => Packets.cat (!a) w (project n v) z) ⟨0,0⟩
  let word := d.word - Lanes.tiles w G big
  ⟨word,mass w word⟩

def prepareCell (a b c : Bool) (m n : Nat) (xs : Array Packets.Pack) : CoreM Value := do
  let name := cellName a b c m n
  define name typ (sliceExpr a (vector a n xs))
  let data := mkConst name
  let p := packetName a b c m
  let pr := mkAppN (mkConst ``transmitted)
    #[bool a,bool b,bool c,nat m,nat n,mkConst (gridTitle a c),mkConst p,data,
      mkConst (p ++ `ok),trueRefl,trueRefl]
  return ⟨data,pr⟩

def generate (a b c : Bool) (lo hi : Nat) (cols := 0) : CoreM Unit := do
  let t ← IO.monoMsNow
  let xs ← input a c
  IO.println s!"loaded {title a b c} in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  let count := if cols == 0 then orders a else cols
  for m in [lo:hi] do
    let t ← IO.monoMsNow
    let zs ← packets a b c m xs
    let u ← IO.monoMsNow
    let values ← (Array.range count).mapM fun n => prepareCell a b c m n zs
    let _ ← blockTable (lineName a b c m) typ (mkApp (side a b c) (nat m)) values 8
    IO.println s!"{title a b c} row {m}: packets {u-t} ms, {count} vectors in {(← IO.monoMsNow)-u} ms"
    (← IO.getStdout).flush

end TrackBatch.Wide.Generation
