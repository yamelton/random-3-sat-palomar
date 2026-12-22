module
public import TrackMidpoint.Vector
import all TrackMidpoint.Vector
@[expose] public section


/-! The packed matrix is proposed from the already verified rows.
Each block is checked by conversion and the assembly theorem preserves
the original beam order, including all reflected rows. -/
namespace TrackMidpoint.Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def packedTy := mkConst `TrackMidpoint.PackedBeam
def packedRowsTy := ltype packedTy
def compactBlock (rear : Bool) (i : Nat) :=
  Name.num (if rear then `TrackMidpoint.rearPackedBlock else `TrackMidpoint.frontPackedBlock) i
def packGroups (rear : Bool) :=
  if rear then `TrackMidpoint.rearPackBlocks else `TrackMidpoint.frontPackBlocks
def packedTable (rear : Bool) :=
  if rear then `TrackMidpoint.rearPacked else `TrackMidpoint.frontPacked
def packing (rear : Bool) :=
  if rear then `TrackMidpoint.rear_packing else `TrackMidpoint.front_packing

def literal (e : Expr) : CoreM Nat := do
  let .lit (.natVal n) := e | throwError "expected natural literal"
  return n

def proposeLane (e : Expr) (n : Nat) (neg : Bool) : CoreM Expr := do
  let mut z := 0
  let mut total := 0
  let mut l := e
  for i in [0:n] do
    unless l.isAppOfArity `List.cons 3 do throwError "missing matrix word"
    let x ← literal l.appFn!.appArg!
    let v := if neg then 281474976710656-x else x
    z := Nat.add z (Nat.shiftLeft v (128*i))
    total := total+v
    l := l.appArg!
  unless l.isAppOfArity `List.nil 1 do throwError "wrong number of matrix words"
  return mkApp2 (mkConst `TrackBatch.Radix.Data.mk) (mkRawNatLit z) (mkRawNatLit total)

def proposeBlock (rear : Bool) (i : Nat) : CoreM Expr := do
  let some (.defnInfo d) := (← getEnv).find? (oneBlock rear i) | throwError "missing row block"
  let n := count rear
  let mut rs := d.value
  let mut out := #[]
  for _ in [0:100] do
    unless rs.isAppOfArity `List.cons 3 do throwError "missing row"
    let r := rs.appFn!.appArg!
    let #[code,wt,xs,ys] := r.getAppArgs | throwError "expected four-field row"
    let v ← literal code
    let j := mkRawNatLit (v/4096)
    let k := ((v%4096 : Nat) : Int)-2048
    let w := mkApp (mkConst `Int.ofNat) wt
    let re ← proposeLane xs n false
    for neg in (if rear then [false,true] else [false]) do
      let im ← proposeLane ys n neg
      let key := mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Nat) (mkConst `Int)
        j (WeightTable.int (if neg then -1-k else k))
      let row := mkApp4 (mkConst `TrackMidpoint.PackedBeam.mk) key w re im
      out := out.push row
    rs := rs.appArg!
  unless rs.isAppOfArity `List.nil 1 do throwError "extra row"
  return out.foldr (lcons packedTy) (lnil packedTy)

def checkedPacked (both rs zs : Expr) :=
  mkApp3 (mkConst `TrackMidpoint.Vector.Checked) both rs zs

def verifyBlock (rear : Bool) (i : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let both := WeightTable.bool rear
  let rs := mkConst (oneBlock rear i)
  let zs := mkConst (compactBlock rear i)
  declare (compactBlock rear i) packedRowsTy (← proposeBlock rear i)
  let tc ← IO.monoMsNow
  let h := mkApp5 (mkConst `TrackMidpoint.Vector.verify) both rs zs reflTrue (refl packedRowsTy zs)
  prove (Name.num (packing rear) i) (checkedPacked both rs zs) h
  IO.println s!"{compactBlock rear i} checked in {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
  (← IO.getStdout).flush

def exportTable (rear : Bool) : CoreM Unit := do
  let ss ← strings rear
  let both := WeightTable.bool rear
  let mut h := mkApp (mkConst `TrackMidpoint.Vector.none) both
  let mut rr := lnil rowsTy
  let mut zz := lnil packedRowsTy
  for j in [0:ss.size] do
    let i := ss.size-1-j
    verifyBlock rear i
    let rs := mkConst (oneBlock rear i)
    let zs := mkConst (compactBlock rear i)
    h := mkApp7 (mkConst `TrackMidpoint.Vector.combine) both rs zs rr zz
      (mkConst (Name.num (packing rear) i)) h
    rr := lcons rowsTy rs rr
    zz := lcons packedRowsTy zs zz
  declare (packGroups rear) (ltype packedRowsTy) zz
  declare (packedTable rear) packedRowsTy
    (mkApp2 (mkConst `List.flatten [.zero]) packedTy (mkConst (packGroups rear)))
  prove (packing rear) (checkedPacked both (mkConst (table rear)) (mkConst (packedTable rear))) h

end TrackMidpoint.Build
