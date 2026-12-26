module
public import Bypass21.Columns
import all Bypass21.Columns
@[expose] public section


/-! Generators for the new prices and their exact matrix products.
Every generated row and column has a separate kernel equality. -/
namespace Bypass21.Build
open Lean ThreeSat ThreeSat.Discount TrackBatch TrackBatch.Index TrackBatch.Index.Build
open TrackBatch.Radix
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

namespace Prices
open TrackBatch.WeightRows (proposed stripes)
open Bypass21.Rows (RowSpec band_ok)

def name := `Bypass21.Rows.matrix
def groupName (i : Nat) := Name.num (name ++ `group) i
def rowName (i : Nat) := Name.num name i
def ty := mkConst ``Data
def spec := mkApp (mkConst ``RowSpec) (mkConst ``proposed)

def generate (lo hi : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let mut vs := #[]
  for i in [lo:hi] do
    let v := (Bypass21.move (coord i)).toNat
    let z := stripes proposed v i 8
    let data := mkApp2 (mkConst ``Data.mk) (CertificateWord.lanes 96 G 0 z.word [5]) (nat z.total)
    let e := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Int)
      (mkApp (mkConst ``Int.ofNat) (nat v))
    let pf := mkApp6 (mkConst ``band_ok) (mkConst ``proposed) (nat v) (nat i) data e trueRefl
    let r ← certified (rowName i) ty (mkApp spec (nat i)) data pf
    vs := vs.push r
    if i % 180 == 179 then
      IO.println s!"W[{lo}..{i+1}) checked in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let _ ← table (groupName lo) ty spec vs lo
  IO.println s!"W[{lo}..{hi}) verified in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def finish (step : Nat) : CoreM Unit := do
  if step == 0 then throwError "expected a positive chunk size"
  let mut out := reference (groupName 0)
  for k in [1:(G+step-1)/step] do
    let i := k*step
    let j := min step (G-i)
    let x := out
    let y := reference (groupName i)
    let d := mkApp4 (mkConst ``branch) ty (nat i) x.data y.data
    let h := mkAppN (mkConst ``link) #[ty,spec,nat 0,nat i,nat j,x.data,y.data,x.proof,y.proof]
    out := ⟨d,h⟩
  let _ ← certified name (natTo ty) (mkApp4 (mkConst ``Segment) ty spec (nat 0) (nat G))
    out.data out.proof
  pure ()

end Prices

namespace Layout
open TrackBatch.Tall (Cell Tape Blocks rows totals Column Transposed mirror blocked compiled)
open TrackBatch.Tall.Generation (nTy dTy cTy listTy nil cons refl)

def mat := mkConst Prices.name
def tableName := `Bypass21.Columns.weights
def rowsName := tableName ++ `rows
def sumName := tableName ++ `sum
def colsName := tableName ++ `cols
def colName (j : Nat) := Name.num colsName j

def blocksName := tableName ++ `blocks

def prepare (size := 64) : CoreM Unit := do
  let mut groups := nil (listTy dTy)
  let mut total := 0
  let mut part := nil dTy
  for i in [:G] do
    let entry := Prices.rowName i
    let x ← Weighted.Generation.read entry
    total := (total <<< 128)+x.total
    part := cons dTy (mkConst entry) part
    if i+1 == G || (i+1)%size == 0 then
      groups := cons (listTy dTy) part groups
      part := nil dTy
  define blocksName (mkConst ``Blocks) groups
  let data := mkApp2 (mkConst ``List.flatten [.zero]) dTy (mkConst blocksName)
  define rowsName (listTy dTy) data
  define sumName nTy (CertificateWord.lanes 128 G 0 total [4,2])
  let e := mkApp (mkConst ``rows) mat
  let hr := mkApp3 (mkConst ``Eq [.succ .zero]) (listTy dTy) (mkConst rowsName) e
  prove (rowsName ++ `ok) hr (refl (listTy dTy) (mkConst rowsName))
  let ht := mkApp3 (mkConst ``Eq [.succ .zero]) nTy (mkApp (mkConst ``totals) (mkConst rowsName)) (mkConst sumName)
  prove (sumName ++ `ok) ht (refl nTy (mkConst sumName))

def finish : CoreM Unit := do
  let t ← IO.monoMsNow
  let mut entries := nil cTy
  let mut rs := #[]
  for k in [:G] do
    let j := G-1-k
    let ref := reference (colName j)
    rs := rs.push ref
    let item := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nTy nTy (nat (mirror j)) ref.data
    entries := cons cTy item entries
  let data := mkConst rowsName
  let spec := mkApp (mkConst ``Column) data
  let cs ← table colsName nTy spec rs.reverse
  let M := mkConst tableName
  let u := mkConst sumName
  let ht := mkApp3 (mkConst ``Transposed) mat M u
  let pf := mkAppN (mkConst ``Tall.certified) #[mat,M,u,data,cs.data,
    mkConst (rowsName ++ `ok),cs.proof,refl (mkConst ``Tape) M,mkConst (sumName ++ `ok)]
  define tableName (mkConst ``Tape) entries
  prove (tableName ++ `ok) ht pf
  IO.println s!"connected all {G} columns in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def fastName := tableName ++ `extract

/-- Only the 64 addressed lanes are used by a column program. -/
def portion (off z : Nat) := (z >>> (96*off)) &&& ((1 <<< 6144)-1)

def cut (off : Nat) (d : Data) : Data := ⟨portion off d.word, 0⟩

def strips (off : Nat) (xs : Blocks) := xs.map (List.map (cut off))

set_option exponentiation.threshold 6144 in
theorem lane_cut (d : Data) (off j : Nat) (hj : j < 64) :
    Tall.component (cut off d) j = Tall.component d (off+j) := by
  change ((((d.word >>> (96*off)) &&& ((1 <<< 6144)-1)) >>> (96*j)) &&& (2^96-1)) =
    ((d.word >>> (96*(off+j))) &&& (2^96-1))
  rw [Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    Nat.mul_add,Nat.add_assoc]
  by_cases hi : i < 96
  · have hh : 96*j+i < 6144 := by omega
    simp [hi,hh]
  · simp [hi]

theorem column_cut (ds : List Data) (off j : Nat) (hj : j < 64) :
    Tall.column (ds.map (cut off)) j = Tall.column ds (off+j) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change Tall.component (cut off d) j + (Tall.column (ds.map (cut off)) j <<< 128) =
      Tall.component d (off+j) + (Tall.column ds (off+j) <<< 128)
    rw [ih,lane_cut d off j hj]

theorem compiledStrip (xs : Blocks) (off : Nat) (f : Nat → Nat)
    (he : f = blocked (strips off xs)) (j z : Nat)
    (hj : Nat.ble (j+1) 64 = true) (hz : f j = z) : Column xs.flatten (off+j) z := by
  have hf : (strips off xs).flatten = xs.flatten.map (cut off) := by
    clear he
    unfold strips
    induction xs with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  have h := compiled _ f he j z hz
  rw [hf] at h
  change Tall.column xs.flatten (off+j) = z
  rw [← column_cut _ _ _ (Nat.le_of_ble_eq_true hj)]
  exact h

def symbolic (vs : Array Nat) (off : Nat) (name : Name) : CoreM Unit := do
  let step := mkApp2 (mkConst ``Nat.mul) (nat 96) (mkBVar 0)
  let mask := nat (2^96-1)
  let add := fun w d x => mkApp2 (mkConst ``Nat.add) d (mkApp2 (mkConst ``Nat.shiftLeft) x (nat w))
  let mut out := nat 0
  let mut part := nat 0
  for i in [:G] do
    -- Distinguish the low limbs of the constants in the reduction cache.
    let word := mkApp2 (mkConst ``Nat.shiftRight) (nat ((vs[i]! <<< 16)+i)) (nat 16)
    let digit := mkApp2 (mkConst ``Nat.land) (mkApp2 (mkConst ``Nat.shiftRight) word step) mask
    part := add 128 digit part
    if i+1 == G || (i+1)%64 == 0 then
      out := add (128*(i%64+1)) part out
      part := nat 0
  let full := mkLambda `j .default nTy out
  let ty := natTo nTy
  define name ty full
  let xs := mkApp2 (mkConst ``strips) (nat off) (mkConst blocksName)
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name)
    (mkApp (mkConst ``blocked) xs)
  prove (name ++ `ok) goal (refl ty (mkConst name))

def fastColumns (lo hi : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let rows ← (Array.range G).mapM fun i => do
    let d ← Weighted.Generation.read (Prices.rowName i)
    return d.word
  let spec := mkApp (mkConst ``Column) (mkConst rowsName)
  for b in [0:(hi-lo+63)/64] do
    let off := lo+b*64
    let name := Name.num fastName off
    let vs := rows.map (portion off)
    symbolic vs off name
    for j in [off:min hi (off+64)] do
      let mut z := 0
      for k in [0:(G+63)/64] do
        let mut a := 0
        let start := k*64
        let stop := min G (start+64)
        for i in [start:stop] do
          a := (a<<<128)+Lanes.lane 96 vs[i]! (j-off)
        z := (z<<<(128*(stop-start)))+a
      let y := mkConst (colName j)
      let pf := mkApp8 (mkConst ``compiledStrip) (mkConst blocksName) (nat off)
        (mkConst name) (mkConst (name ++ `ok)) (nat (j-off)) y trueRefl (refl nTy y)
      let _ ← Index.Build.certified (colName j) nTy (mkApp spec (nat j)) (CertificateWord.lanes 128 G 0 z [6]) pf
    if b % 4 == 0 then
      IO.println s!"transpose {lo}..{min hi (off+64)} in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  IO.println s!"transpose {lo}..{hi} checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end Layout

namespace Product
open Layout (mat tableName colName sumName)
open TrackBatch.Tall.Generation (applyMatrix dTy)
open TrackBatch.Weighted.Generation (Pair source)
open Bypass21.Columns (checked)

def familyName (b c : Bool) :=
  Name.str `Bypass21.Product ("family" ++ Slices.Generation.title false b c)
def lineName (b c : Bool) (m : Nat) := Name.num (familyName b c) m
def cellName (b c : Bool) (m n : Nat) := Name.num (lineName b c m) n
def ty := mkConst ``Data
def matrix := mkConst Prices.name
def spec (b c : Bool) := mkApp2 (mkConst ``Pair) matrix (source b c)

def finish (b c : Bool) : CoreM Unit := do
  let p := mkLambda `m .default (mkConst ``Nat)
    (mkApp4 (mkConst ``Segment) ty (mkApp (spec b c) (mkBVar 0)) (nat 0) (nat 22))
  let xs := (Array.range 22).map fun i => reference (lineName b c i)
  let _ ← table (familyName b c) (natTo ty) p xs
  pure ()

def solve (b c : Bool) (lo hi : Nat) (cols := 22) : CoreM Unit := do
  let t ← IO.monoMsNow
  let X ← (Array.range G).mapM fun j => do readRaw (← readDefinition (colName j))
  let s ← readRaw (← readDefinition sumName)
  let input := Weighted.Generation.source b c
  let spec := spec b c
  for m in [lo:hi] do
    let mut vs := #[]
    for n in [:cols] do
      let y ← Weighted.Generation.read (Slices.Generation.cellName false b c m n)
      let d := Slices.Generation.dataExpr (applyMatrix X s y)
      let e := mkAppN (mkConst ``checked) #[mat,mkConst tableName,mkConst sumName,
        mkConst ``WeightRows.proposed,bool b,bool c,input,nat m,nat n,d,
        mkConst (Prices.name ++ `ok),mkConst (tableName ++ `ok),
        mkConst (Slices.Generation.familyName false b c ++ `ok),trueRefl,trueRefl,trueRefl]
      let v ← Index.Build.certified (cellName b c m n) dTy (mkApp2 spec (nat m) (nat n)) d e
      vs := vs.push v
      if m == lo && n == 0 then
        IO.println s!"first V({b},{c})[{m},{n}] verified in {(← IO.monoMsNow)-t} ms"
        (← IO.getStdout).flush
    let _ ← table (lineName b c m) (mkConst ``Data) (mkApp spec (nat m)) vs
    IO.println s!"V({b},{c})[{m},0..{cols}) complete at {(← IO.monoMsNow)-t} ms"
    (← IO.getStdout).flush

end Product
end Bypass21.Build
