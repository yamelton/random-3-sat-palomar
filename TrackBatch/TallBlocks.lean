module
public import TrackBatch.TallGenerator
import all TrackBatch.TallGenerator
@[expose] public section


/-! Blocked transposition. Short intermediate words reduce both temporary
allocation and the total amount of shifting required by the kernel. -/
namespace TrackBatch.Tall
open Radix Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Blocks := List (List Data)

noncomputable def blocked (xs : Blocks) (j : Nat) :=
  List.rec (motive:=fun _ => Nat) 0 (fun ys _ acc => Nat.add (column ys j)
    (Nat.shiftLeft acc (Nat.mul 128 ys.length))) xs

theorem collect_add {α : Type} (f : α → Nat) (xs ys : List α) :
    collect f (xs++ys) = collect f xs + collect f ys*base 128^xs.length := by
  induction xs with
  | nil => simp [collect]
  | cons a xs ih =>
    rw [List.length_cons,pow_succ]
    change f a + (collect f (xs++ys) <<< 128) = f a + (collect f xs <<< 128) + _
    rw [ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    unfold base
    ring

theorem blocked_eq (xs : Blocks) (j : Nat) : blocked xs j = column xs.flatten j := by
  induction xs with
  | nil => rfl
  | cons ys xs ih =>
    change column ys j + (blocked xs j <<< (128*ys.length)) = _
    rw [ih,List.flatten_cons,Nat.shiftLeft_eq,pow_mul]
    exact (collect_add (fun d => component d j) ys xs.flatten).symm

theorem block_checked (xs : Blocks) (j z : Nat) (h : blocked xs j = z) :
    Column xs.flatten j z := (blocked_eq xs j).symm.trans h

namespace Generation
open Lean Index.Build ThreeSat ThreeSat.Discount

def blocksName := tableName ++ `blocks

def prepare (size := 64) : CoreM Unit := do
  let mut groups := nil (listTy dTy)
  let mut total := 0
  let mut part := nil dTy
  for i in [:G] do
    let entry := WeightRows.Generation.rowName i
    let x ← Weighted.Generation.read entry
    total := (total <<< 128)+x.total
    part := cons dTy (mkConst entry) part
    if i+1 == G || (i+1)%size == 0 then
      groups := cons (listTy dTy) part groups
      part := nil dTy
  define blocksName (mkConst ``Blocks) groups
  let data := mkApp2 (mkConst ``List.flatten [.zero]) dTy (mkConst blocksName)
  define rowsName (listTy dTy) data
  define sumName nTy (nat total)
  let e := mkApp (mkConst ``rows) mat
  let hr := mkApp3 (mkConst ``Eq [.succ .zero]) (listTy dTy) (mkConst rowsName) e
  prove (rowsName ++ `ok) hr (refl (listTy dTy) (mkConst rowsName))
  let ht := mkApp3 (mkConst ``Eq [.succ .zero]) nTy (mkApp (mkConst ``totals) (mkConst rowsName)) (mkConst sumName)
  prove (sumName ++ `ok) ht (refl nTy (mkConst sumName))

def columns (lo hi : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let vs ← (Array.range G).mapM fun i => do
    let d ← Weighted.Generation.read (WeightRows.Generation.rowName i)
    return d.word
  let spec := mkApp (mkConst ``Column) (mkConst rowsName)
  for j in [lo:hi] do
    let mut z := 0
    for k in [0:(G+63)/64] do
      let mut a := 0
      let start := k*64
      let stop := min G (start+64)
      for i in [start:stop] do
        a := (a<<<128)+Lanes.lane 96 vs[i]! j
      z := (z<<<(128*(stop-start)))+a
    let pf := mkApp4 (mkConst ``block_checked) (mkConst blocksName) (nat j) (nat z) (refl nTy (nat z))
    let _ ← Index.Build.certified (colName j) nTy (mkApp spec (nat j)) (nat z) pf
    if j == lo || (j+1)%200 == 0 then
      IO.println s!"transpose {lo}..{j+1} in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  IO.println s!"transpose {lo}..{hi} checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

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

end Generation
end TrackBatch.Tall
