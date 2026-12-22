module
public import Bypass21.Schur
import all Bypass21.Schur
public import TrackBatch.GramGenerator
import all TrackBatch.GramGenerator
public import Bypass21.ContractionGen
import all Bypass21.ContractionGen
@[expose] public section


namespace Bypass21.Schur.Generation
open Lean ThreeSat ThreeSat.Batch TrackBatch.Index.Build TrackPower

def proposedRow (X : Inputs) (w i : Nat) : Nat := Id.run do
  let mut word := 0
  for k in [:384] do
    word := (word <<< 64) + number X w i (383-k)
  return word

def sourceTable (b c : Bool) : CoreM TrackBatch.Covariance.Table := do
  let x ← (Array.range 384).mapM fun i => do
    readRaw (← readDefinition (Contraction.Generation.rowName b c i))
  return fun i => x[i]!

def sourceExpr (b c : Bool) := mkConst (Contraction.Generation.tableName b c)

def generate : CoreM Unit := do
  let t ← IO.monoMsNow
  let w ← readRaw (← readDefinition ``Bypass21.Coordinates.word)
  let X := Inputs.mk (← sourceTable false false) (← sourceTable false true)
    (← sourceTable true true)
  let x := `Bypass21.Schur.sources
  define x (mkConst ``Inputs)
    (mkApp3 (mkConst ``Inputs.mk) (sourceExpr false false) (sourceExpr false true)
      (sourceExpr true true))
  let name := `Bypass21.Schur.rows
  let spec := mkApp2 (mkConst ``Bypass21.Schur.Row) (mkConst x) (mkConst ``Bypass21.Coordinates.word)
  let mut rows := #[]
  let mut words := #[]
  for i in [:384] do
    let value := proposedRow X w i
    let z := nat value
    let e ← certified (Name.num name i) (mkConst ``Nat) (mkApp spec (nat i)) z
      (TrackBatch.Covariance.Generation.pairRefl z)
    rows := rows.push e
    words := words.push value
  let _ ← table name (mkConst ``Nat) spec rows
  IO.println s!"Schur matrix assembled in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  let H := mkApp (mkConst ``Dense.lane) (mkConst name)
  TrackBatch.Gram.Generation.generate `Bypass21.Schur.gram H 384 Replay.slack Batch.tol words

end Bypass21.Schur.Generation
