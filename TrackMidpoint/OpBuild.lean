module
public import TrackMidpoint.Op
import all TrackMidpoint.Op
public import TrackMidpoint.Transpose
import all TrackMidpoint.Transpose
public import TrackBatch.GramGenerator
import all TrackBatch.GramGenerator
@[expose] public section


/-! Numerical proposals for the lower triangle. Every encoded row is
checked directly against the certified column products. -/
namespace TrackMidpoint.Build
open Lean TrackBatch
set_option Elab.async false
set_option maxHeartbeats 0

def opRows (rear : Bool) :=
  if rear then `TrackMidpoint.rearLower else `TrackMidpoint.frontLower
def opPlan (rear : Bool) :=
  if rear then `TrackMidpoint.rearTest else `TrackMidpoint.frontTest

def natBoolRefl (z : Expr) :=
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Bool)
  let v := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Bool) z
    (mkConst ``Bool.true)
  refl ty v

def opBuild (rear : Bool) (limit : Nat := 0) : CoreM Unit := do
  let t₀ ← IO.monoMsNow
  let b := !rear
  let n := if limit == 0 then count rear else limit
  let r := if rear then 11200 else 3400
  let name := opRows rear
  let mut vs := #[]
  for i in [:n] do vs := vs.push (← loadColumn rear i)
  let spec := mkApp3 (mkConst ``Operator.Packed) (WeightTable.bool b) (mkRawNatLit r)
    (mkConst (columns rear))
  let mut full := Array.replicate n (0:Nat)
  let mut xs := #[]
  for i in [:n] do
    let t ← IO.monoMsNow
    let p := vs[i]!
    let mut w := 0
    for j in [:i+1] do
      let q := vs[j]!
      let z := (Operator.value b r p q i j + Gram.code).toNat
      unless 0 < z && z < 2^64 do throwError "bad operator entry ({i},{j})"
      w := w + (z <<< (64*j))
      if j < i then full := full.set! j (full[j]! + (z <<< (64*i)))
    full := full.set! i w
    let target := Name.num name i
    let pred := mkApp spec (mkRawNatLit i)
    let tc ← IO.monoMsNow
    let x ← Index.Build.certified target (mkConst ``Nat) pred (mkRawNatLit w)
      (natBoolRefl (mkConst target))
    xs := xs.push x
    if i ≤ 2 || i % 16 == 15 || i+1 == n then
      IO.println s!"{target} checked in {tc-t}+{(← IO.monoMsNow)-tc}ms"
      (← IO.getStdout).flush
  let _ ← Index.Build.table name (mkConst ``Nat) spec xs
  IO.println s!"{name} checked {n} triangular rows in {(← IO.monoMsNow)-t₀}ms"
  (← IO.getStdout).flush
  let H := mkApp (mkConst ``Operator.tri) (mkConst name)
  Gram.Generation.generate (opPlan rear) H n (2^46) (2^36) full

end TrackMidpoint.Build
