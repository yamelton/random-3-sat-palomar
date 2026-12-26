module
public import TrackBatch.WideGenerator
import all TrackBatch.WideGenerator
@[expose] public section


/-! The leading term of the imaginary sequence is identically zero.
Give the packed constants distinct low bits while constructing the
expression, then shift them out before checking the value. -/
namespace TrackBatch.Wide.Generation.Tagged
open Lean Index.Build Slices.Generation Slices Radix ThreeSat.Batch ThreeSat.Discount

def tagged (j : Nat) (zs : Array Packets.Pack) := Id.run do
  let mut out := nil packTy
  for i in [:zs.size] do
    let k := zs.size-1-i
    let some d := zs[k]? | continue
    let shifted := wordExpr ((d.word <<< 16)+(100*j+k))
    let word := mkApp2 (mkConst ``Nat.shiftRight) shifted (nat 16)
    let cell := mkApp2 (mkConst ``Packets.Pack.mk) (nat d.len) word
    out := cons packTy cell out
  return out

def packets (a b c : Bool) (m : Nat) (xs : BatchRows) : CoreM (Array Packets.Pack) := do
  let mut all := nil packTy
  let mut src := nil groupTy
  let mut ok := trueRefl
  let mut out := #[]
  for i in [:21] do
    let j := 20-i
    let strip := stripName a b c m j
    let zs := xs[j]!.map (predictedGroup a b m)
    out := zs ++ out
    define strip packsTy (tagged j zs)
    let y := mkConst (partName a c j)
    let z := mkConst strip
    let test := mkApp5 (mkConst ``testPacks) (bool a) (bool b) (nat m) y z
    prove (strip ++ `ok) (eqTrue test) trueRefl
    ok := mkAppN (mkConst ``joinPacks)
      #[bool a,bool b,nat m,y,src,z,all,mkConst (strip ++ `ok),ok]
    all := append packTy z all
    src := append groupTy y src
  let p := packetName a b c m
  let g := gridTitle a c
  define p packsTy all
  let args := #[bool a,bool b,bool c,nat m,mkConst g,mkConst p]
  let pr := mkAppN (mkConst ``issued) (args ++ #[mkConst (g ++ `ok),trueRefl,ok])
  prove (p ++ `ok) (mkAppN (mkConst ``Issued) args) pr
  return out

def generate (a b c : Bool) (lo hi : Nat) (cols := 0) : CoreM Unit := do
  let t ← IO.monoMsNow
  let xs ← input a c
  IO.println s!"loaded {title a b c} in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  let count := if cols == 0 then orders a else cols
  for m in [lo:hi] do
    let t ← IO.monoMsNow
    let zs ← packets a b c m xs
    let u ← IO.monoMsNow
    let values ← (Array.range count).mapM fun n => prepareCell a b c m n zs
    let _ ← blockTable (lineName a b c m) typ (mkApp (side a b c) (nat m)) values 8
    IO.println s!"{title a b c} row {m}: packets {u-t} ms, {count} vectors in {(← IO.monoMsNow)-u} ms"
    (← IO.getStdout).flush

end TrackBatch.Wide.Generation.Tagged
