module
public import TrackBatch.TallBlocks
import all TrackBatch.TallBlocks
@[expose] public section


/-! Pre-expand the traversal once with a symbolic column address. The
resulting function is compared to the full recursive computation by
conversion, universally in the address, before it is used. -/
namespace TrackBatch.Tall
open Radix

theorem compiled (xs : Blocks) (f : Nat → Nat) (he : f = blocked xs) (j z : Nat)
    (hz : f j = z) : Column xs.flatten j z := by
  apply block_checked
  rw [← he,hz]

namespace Generation
open Lean Index.Build ThreeSat ThreeSat.Discount

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def fastName := tableName ++ `extract

def symbolic (mode : Nat) (name : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let step := mkApp2 (mkConst ``Nat.mul) (nat 96) (mkBVar 0)
  let mask := nat (2^96-1)
  let add := fun w d x => mkApp2 (mkConst ``Nat.add) d (mkApp2 (mkConst ``Nat.shiftLeft) x (nat w))
  let mut out := nat 0
  let mut part := nat 0
  for i in [:G] do
    let entry := WeightRows.Generation.rowName i
    let word ← if mode == 0 then pure (mkApp (mkConst ``Data.word) (mkConst entry)) else do
      let x ← Weighted.Generation.read entry
      pure <| if mode == 1 then mkApp2 (mkConst ``Nat.shiftRight) (nat ((x.word<<<16)+i)) (nat 16)
             else nat x.word
    let digit := mkApp2 (mkConst ``Nat.land) (mkApp2 (mkConst ``Nat.shiftRight) word step) mask
    part := add 128 digit part
    if i+1 == G || (i+1)%64 == 0 then
      out := add (128*(i%64+1)) part out
      part := nat 0
  let full := mkLambda `j .default nTy out
  let ty := natTo nTy
  define name ty full
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name)
    (mkApp (mkConst ``blocked) (mkConst blocksName))
  prove (name ++ `ok) goal (refl ty (mkConst name))
  IO.println s!"symbolic column program {name} verified in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def fastColumns (lo hi : Nat) (name := fastName) : CoreM Unit := do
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
    let pf := mkApp6 (mkConst ``compiled) (mkConst blocksName) (mkConst name) (mkConst (name ++ `ok))
      (nat j) (nat z) (refl nTy (nat z))
    let _ ← Index.Build.certified (colName j) nTy (mkApp spec (nat j)) (nat z) pf
    if j == lo || (j+1)%200 == 0 then
      IO.println s!"fast transpose {lo}..{j+1} in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  IO.println s!"fast transpose {lo}..{hi} checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end Generation
end TrackBatch.Tall
