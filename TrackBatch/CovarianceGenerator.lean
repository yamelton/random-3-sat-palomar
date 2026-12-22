module
public import TrackBatch.Covariance
import all TrackBatch.Covariance
public import TrackBatch.WeightedGenerator
import all TrackBatch.WeightedGenerator
@[expose] public section


namespace TrackBatch.Covariance.Generation
open Lean ThreeSat ThreeSat.Batch Radix Index.Build

def title (b c : Bool) := Slices.Generation.digitString b ++ Slices.Generation.digitString c

def tableName (b c : Bool) := Name.str `TrackBatch.Covariance ("table" ++ title b c)
def rowName (b c : Bool) (i : Nat) := Name.num (tableName b c) i

def inputs (b c : Bool) : CoreM (Family × Family) := do
  let a ← (Array.range (orders true)).mapM fun m =>
    (Array.range (orders true)).mapM fun n =>
      Weighted.Generation.read (Slices.Generation.cellName true b c m n)
  let v ← (Array.range (orders false)).mapM fun m =>
    (Array.range (orders false)).mapM fun n =>
      Weighted.Generation.read (Weighted.Generation.cellName b c m n)
  let get := fun (x : Array (Array Data)) (i j : Nat) => (x[i]!)[j]?.getD ⟨0,0⟩
  return (get a,get v)

def suggest (A V : Family) (w i : Nat) : Nat := Id.run do
  let mut word := 0
  for k in [:336] do
    let j := 335-k
    word := (word <<< 128) + rowAt A V w i j
  return word

def pairRefl (z : Expr) : Expr :=
  let n := mkConst ``Nat
  let b := mkConst ``Bool
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) n b
  let v := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) n b z (bool true)
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty v

def generate (b c : Bool) (length := 336) : CoreM Unit := do
  let start ← IO.monoMsNow
  let w ← readRaw (← readDefinition ``Coordinates.word)
  let (A,V) ← inputs b c
  let a := mkConst (Slices.Generation.familyName true b c)
  let v := mkConst (Weighted.Generation.familyName b c)
  let spec := mkApp3 (mkConst ``Covariance.Row) a v (mkConst ``Coordinates.word)
  let mut rows := #[]
  for i in [:length] do
    let z := nat (suggest A V w i)
    let e ← certified (rowName b c i) (mkConst ``Nat) (mkApp spec (nat i)) z (pairRefl z)
    rows := rows.push e
    if i == 0 || (i+1) % 40 == 0 then
      IO.println s!"cov{title b c} row {i+1}/{length} in {(← IO.monoMsNow)-start} ms"
      (← IO.getStdout).flush
  let _ ← table (tableName b c) (mkConst ``Nat) spec rows
  IO.println s!"cov{title b c} completed in {(← IO.monoMsNow)-start} ms"
  (← IO.getStdout).flush

end TrackBatch.Covariance.Generation
