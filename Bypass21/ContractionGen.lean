module
public import Bypass21.Contraction
import all Bypass21.Contraction
public import Bypass21.Build
import all Bypass21.Build
public import TrackBatch.CovarianceGenerator
import all TrackBatch.CovarianceGenerator
@[expose] public section


namespace Bypass21.Contraction.Generation
open Lean ThreeSat ThreeSat.Batch TrackBatch TrackBatch.Radix TrackBatch.Index.Build
open TrackBatch.Covariance (Family Table)
open TrackBatch.Covariance.Generation (title pairRefl)

def tableName (b c : Bool) := Name.str `Bypass21.Contraction ("table" ++ title b c)
def rowName (b c : Bool) (i : Nat) := Name.num (tableName b c) i

def inputs (b c : Bool) : CoreM (Family × Family) := do
  let a ← (Array.range (orders true)).mapM fun m =>
    (Array.range (orders true)).mapM fun n =>
      Weighted.Generation.read (Slices.Generation.cellName true b c m n)
  let v ← (Array.range (orders false)).mapM fun m =>
    (Array.range (orders false)).mapM fun n =>
      Weighted.Generation.read (Build.Product.cellName b c m n)
  let get := fun (x : Array (Array Data)) (i j : Nat) => (x[i]!)[j]?.getD ⟨0,0⟩
  return (get a,get v)

def suggest (A V : Family) (b c : Bool) (w i : Nat) : Nat := Id.run do
  let mut word := 0
  for k in [:384] do
    let j := 383-k
    word := (word <<< 128) + next A V w b c i j
  return word

def generate (b c : Bool) (length := 384) : CoreM Unit := do
  let start ← IO.monoMsNow
  let w ← readRaw (← readDefinition ``Bypass21.Coordinates.word)
  let (A,V) ← inputs b c
  let a := mkConst (Slices.Generation.familyName true b c)
  let v := mkConst (Build.Product.familyName b c)
  let spec := mkApp5 (mkConst ``Contraction.Row) a v (mkConst ``Bypass21.Coordinates.word) (bool b) (bool c)
  let mut rows := #[]
  for i in [:length] do
    let z := nat (suggest A V b c w i)
    let e ← certified (rowName b c i) (mkConst ``Nat) (mkApp spec (nat i)) z (pairRefl z)
    rows := rows.push e
    if i == 0 || (i+1) % 40 == 0 then
      IO.println s!"cov{title b c} row {i+1}/{length} in {(← IO.monoMsNow)-start} ms"
      (← IO.getStdout).flush
  let _ ← table (tableName b c) (mkConst ``Nat) spec rows
  IO.println s!"cov{title b c} completed in {(← IO.monoMsNow)-start} ms"
  (← IO.getStdout).flush

end Bypass21.Contraction.Generation
