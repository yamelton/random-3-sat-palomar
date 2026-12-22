module
public import TrackMidpoint.Program
import all TrackMidpoint.Program
public import TrackMidpoint.Fast
import all TrackMidpoint.Fast
@[expose] public section


namespace TrackMidpoint.Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0

def program (rear : Bool) :=
  if rear then `TrackMidpoint.rearCost else `TrackMidpoint.frontCost
def programProof (rear : Bool) :=
  if rear then `TrackMidpoint.rear_program else `TrackMidpoint.front_program

/- Each literal is converted back to its exact value by a primitive shift.
Distinct low bits prevent collisions between the large intermediate terms
whose low limbs would otherwise all vanish. The kernel checks the entire
function against the decoded data. -/
def labeled (id x : Nat) :=
  mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit ((x <<< 16) + id)) (mkRawNatLit 16)

def indexedCode (rear : Bool) (i : Nat) (xs : Array PackedBeam) : Expr := Id.run do
  let mut sum := mkRawNatLit 0
  for k in [0:xs.size] do
    let j := xs.size-1-k
    if !rear || j%2 == 0 then
      let some x := xs[j]? | continue
      let id := 4*(200*i+j)
      let e := mkApp7 (mkBVar (if 0 ≤ x.key.2 then 1 else 0))
        (mkRawNatLit x.key.1) (mkRawNatLit (Charge.index x.key.2)) (mkRawNatLit x.wt.toNat)
        (labeled id x.re.word) (labeled (id+1) x.im.word)
        (labeled (id+2) (x.re.total <<< 528)) (labeled (id+3) (x.im.total <<< 528))
      sum := mkApp2 (mkBVar 2) e sum
  let n := mkConst ``Nat
  let addTy := Expr.forallE .anonymous n (.forallE .anonymous n n .default) .default
  return mkLambda `add .default addTy (mkLambda `pos .default emitTy (mkLambda `neg .default emitTy sum))

def buildIndexed (rear : Bool) (i : Nat) : CoreM Unit := do
  let xs ← loadRows rear i
  let c := blockCode rear i
  declare c codeTy (indexedCode rear i xs)
  let lhs := mkApp2 (mkConst ``TrackMidpoint.Fast.code) (WeightTable.bool rear)
    (mkConst (compactBlock rear i))
  prove (blockCodeProof rear i) (eq codeTy lhs (mkConst c)) (refl codeTy (mkConst c))

def emitAll (rear : Bool) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ss ← strings rear
  let both := WeightTable.bool rear
  let n := mkRawNatLit (count rear)
  let mut h := mkApp2 (mkConst `TrackMidpoint.Fast.start) both n
  let mut target := mkConst `TrackMidpoint.Fast.zero
  let mut blocks := lnil packedRowsTy
  for j in [0:ss.size] do
    let i := ss.size-1-j
    buildIndexed rear i
    let xs := mkConst (compactBlock rear i)
    let c := mkConst (blockCode rear i)
    let even := refl (mkConst `Nat) (mkRawNatLit 0)
    h := mkApp9 (mkConst `TrackMidpoint.Fast.step) both n xs blocks c target
      (mkConst (blockCodeProof rear i)) even h
    let fn := mkApp3 (mkConst `TrackMidpoint.Fast.execute) both n c
    target := mkApp2 (mkConst `TrackMidpoint.Fast.join) fn target
    blocks := lcons packedRowsTy xs blocks
  declare (program rear) costTy target
  let lhs := mkApp3 (mkConst `TrackMidpoint.Fast.original) both n (mkConst (packedTable rear))
  prove (programProof rear) (eq costTy lhs (mkConst (program rear))) h
  IO.println s!"{program rear} verified for all five inputs in {(← IO.monoMsNow)-t} ms"

end TrackMidpoint.Build
