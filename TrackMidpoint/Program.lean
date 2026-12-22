module
public import TrackMidpoint.FastKernel
import all TrackMidpoint.FastKernel
public import TrackMidpoint.Export
import all TrackMidpoint.Export
@[expose] public section


namespace TrackMidpoint.Build
open Lean TrackBatch
set_option Elab.async false
set_option maxHeartbeats 0

def fromNat (e : Expr) : CoreM Int := do
  let k ← literal e.appArg!
  if e.isAppOfArity `Int.ofNat 1 then return Int.ofNat k
  if e.isAppOfArity `Int.negSucc 1 then return Int.negSucc k
  throwError "expected signed literal"

def rowData (e : Expr) : CoreM Radix.Data := do
  let #[a,b] := e.getAppArgs | throwError "expected a packed word and its sum"
  return ⟨← literal a, ← literal b⟩

def packedRows (e : Expr) (count : Nat) : CoreM (Array PackedBeam) := do
  let mut rs := e
  let mut out := #[]
  for _ in [0:count] do
    unless rs.isAppOfArity `List.cons 3 do throwError "missing packed row"
    let #[key,wt,r,i] := rs.appFn!.appArg!.getAppArgs | throwError "expected a packed beam"
    let j ← literal key.appFn!.appArg!
    let k ← fromNat key.appArg!
    let w ← fromNat wt
    let x ← rowData r
    let y ← rowData i
    out := out.push (PackedBeam.mk (j,k) w x y)
    rs := rs.appArg!
  unless rs.isAppOfArity `List.nil 1 do throwError "unexpected packed rows"
  return out

def loadRows (rear : Bool) (i : Nat) : CoreM (Array PackedBeam) := do
  let some (.defnInfo d) := (← getEnv).find? (compactBlock rear i) | throwError "missing packed block"
  packedRows d.value (if rear then 200 else 100)

def codeTy := mkConst `TrackMidpoint.Fast.Code
def costTy := mkConst `TrackMidpoint.Fast.Cost
def emitTy := mkConst `TrackMidpoint.Fast.Emit

def unroll (rear : Bool) (xs : Array PackedBeam) : Expr := Id.run do
  let mut sum := mkRawNatLit 0
  for i in [0:xs.size] do
    let j := xs.size-1-i
    if !rear || j%2 == 0 then
      let some x := xs[j]? | continue
      let funId := if 0 ≤ x.key.2 then 1 else 0
      let e := mkApp7 (mkBVar funId) (mkRawNatLit x.key.1) (mkRawNatLit (Charge.index x.key.2))
        (mkRawNatLit x.wt.toNat) (mkRawNatLit x.re.word) (mkRawNatLit x.im.word)
        (mkRawNatLit (x.re.total <<< 528)) (mkRawNatLit (x.im.total <<< 528))
      sum := mkApp2 (mkBVar 2) e sum
  let n := mkConst `Nat
  let addTy := Expr.forallE .anonymous n (.forallE .anonymous n n .default) .default
  return .lam `add addTy (.lam `pos emitTy (.lam `neg emitTy sum .default) .default) .default

def blockCode (rear : Bool) (i : Nat) :=
  Name.num (if rear then `TrackMidpoint.rearCode else `TrackMidpoint.frontCode) i
def blockCodeProof (rear : Bool) (i : Nat) :=
  Name.num (if rear then `TrackMidpoint.rearCodeEq else `TrackMidpoint.frontCodeEq) i

def specialize (rear : Bool) (i : Nat) : CoreM Unit := do
  let xs ← loadRows rear i
  let c := blockCode rear i
  declare c codeTy (unroll rear xs)
  let lhs := mkApp2 (mkConst `TrackMidpoint.Fast.code) (WeightTable.bool rear)
    (mkConst (compactBlock rear i))
  prove (blockCodeProof rear i) (eq codeTy lhs (mkConst c)) (refl codeTy (mkConst c))

end TrackMidpoint.Build
