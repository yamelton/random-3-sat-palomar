module
public import TrackBatch.CertificateWord
public import TrackMidpoint.Columns
import all TrackMidpoint.Columns
public import TrackMidpoint.Program
import all TrackMidpoint.Program
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Propose whole columns from the checked row literals and validate each
proposal independently. The final function is a balanced indexed table. -/
namespace TrackMidpoint.Build
open Lean TrackBatch Cols
set_option Elab.async false
set_option maxHeartbeats 0

def colTy := mkConst ``Cols.Column
def pairTy := mkConst ``Cols.Pair

def columns (rear : Bool) :=
  if rear then `TrackMidpoint.rearColumns else `TrackMidpoint.frontColumns

def proposeColumn (groups : Array (Array PackedBeam)) (j : Nat) (b : Bool) : Cols.Column :=
  Id.run do
    let mut z := Cols.nil
    for xs in groups do
      let mut part := Cols.nil
      for q in xs do
        let x := Cols.read b j q
        part := Cols.join part ⟨128,x,x,x⟩
      z := Cols.join z part
    return z

def colExpr (z : Cols.Column) :=
  mkApp4 (mkConst ``Cols.Column.mk) (mkRawNatLit z.bits)
    (TrackBatch.CertificateWord.lanes 128 (z.bits/128) 0 z.word [2])
    (TrackBatch.CertificateWord.lanes 128 (z.bits/128) 0 z.rev [2]) (mkRawNatLit z.total)

def parseCol (v : Expr) : CoreM Cols.Column := do
  let #[a,b,c,d] := v.getAppArgs | throwError "expected column with length, words and sum"
  return ⟨← literal a,← literal b,← literal c,← literal d⟩

def loadColumn (rear : Bool) (j : Nat) : CoreM Cols.Pair := do
  let v ← Index.Build.readDefinition (Name.num (columns rear) j)
  let #[a,b] := v.getAppArgs | throwError "expected pair of columns"
  return ⟨← parseCol a, ← parseCol b⟩

def loadGroups (rear : Bool) : CoreM (Array (Array PackedBeam)) := do
  let mut groups := #[]
  for i in [:if rear then 56 else 34] do
    groups := groups.push (← loadRows rear i)
  return groups

def transpose (rear : Bool) (limit : Nat := 0) : CoreM Unit := do
  let start ← IO.monoMsNow
  let groups ← loadGroups rear
  let name := columns rear
  let spec := mkApp (mkConst ``Cols.agrees) (mkConst (packGroups rear))
  let mut xs := #[]
  let n := if limit == 0 then count rear else limit
  for j in [:n] do
    let t ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    let re := proposeColumn groups j false
    let im := proposeColumn groups j true
    let value := mkApp2 (mkConst ``Cols.Pair.mk) (colExpr re) (colExpr im)
    let target := Name.num name j
    let pred := mkApp spec (mkRawNatLit j)
    let tc ← IO.monoMsNow
    let x ← Index.Build.certified target pairTy pred value (refl pairTy (mkConst target))
    xs := xs.push x
    if j ≤ 2 || j % 8 == 7 || j+1 == n then
      IO.println s!"{target} checked in {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
      (← IO.getStdout).flush
  let _ ← Index.Build.table name pairTy spec xs
  IO.println s!"{name} checked {xs.size} pairs of columns in {(← IO.monoMsNow)-start}ms"
  (← IO.getStdout).flush

end TrackMidpoint.Build
