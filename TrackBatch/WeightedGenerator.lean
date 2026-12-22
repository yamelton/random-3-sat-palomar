module
public import TrackBatch.Weighted
import all TrackBatch.Weighted
public import TrackBatch.SliceGenerator
import all TrackBatch.SliceGenerator
public import TrackBatch.WeightGenerator
import all TrackBatch.WeightGenerator
@[expose] public section


namespace TrackBatch.Weighted.Generation
open Radix Index Lean Index.Build ThreeSat.Discount

abbrev Matrix := Nat → Nat → Data

def Pair (X : Nat → Data) (Y : Matrix) (m n : Nat) (z : Data) :=
  Output X (Y m n) z

def familyName (b c : Bool) :=
  Name.str `TrackBatch.Weighted ("family" ++ Slices.Generation.title false b c)
def lineName (b c : Bool) (m : Nat) := Name.num (familyName b c) m
def cellName (b c : Bool) (m n : Nat) := Name.num (lineName b c m) n
def ty := mkConst ``Data
def matrix := mkConst WeightRows.Generation.name
def source (b c : Bool) := mkConst (Slices.Generation.familyName false b c)
def spec (b c : Bool) := mkApp2 (mkConst ``Pair) matrix (source b c)

def read (name : Name) : CoreM Data := do
  let d ← readDefinition name
  let #[w,t] := d.getAppArgs | throwError "expected packed pair at {name}"
  return ⟨← readRaw w,← readRaw t⟩

def row (X : Nat → Data) (b c : Bool) (m : Nat) (cols := 22) : CoreM Unit := do
  let t ← IO.monoMsNow
  let mut vs := #[]
  for n in [:cols] do
    let y ← read (Slices.Generation.cellName false b c m n)
    let z := stored X y
    let d := Slices.Generation.dataExpr z
    let u := mkApp2 (source b c) (nat m) (nat n)
    let h := mkApp4 (mkConst ``output_ok) matrix u d trueRefl
    let r ← certified (cellName b c m n) ty (mkApp2 (spec b c) (nat m) (nat n)) d h
    vs := vs.push r
    if n == 0 then
      IO.println s!"V({b},{c})[{m},0] checked in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let _ ← table (lineName b c m) ty (mkApp (spec b c) (nat m)) vs
  IO.println s!"V({b},{c})[{m},0..{cols}) checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def generate (b c : Bool) (lo hi : Nat) (cols := 22) : CoreM Unit := do
  let ws ← (Array.range G).mapM fun i => read (WeightRows.Generation.rowName i)
  let X := fun i => ws[i]?.getD ⟨0,0⟩
  for m in [lo:hi] do row X b c m cols

def finish (b c : Bool) : CoreM Unit := do
  let p := mkLambda `m .default (mkConst ``Nat)
    (mkApp4 (mkConst ``Segment) ty (mkApp (spec b c) (mkBVar 0)) (nat 0) (nat 22))
  let xs := (Array.range 22).map fun i => reference (lineName b c i)
  let _ ← table (familyName b c) (natTo ty) p xs
  pure ()

end TrackBatch.Weighted.Generation
