module
public import TrackGrams.WinCross
import all TrackGrams.WinCross
public import TrackBatch.GramGenerator
import all TrackBatch.GramGenerator
public import TrackMidpoint.RearColumns
import all TrackMidpoint.RearColumns
@[expose] public section


/-! Generate a lower triangular table of the high block and check each
published entry. The final replay runs on the symmetric extension. -/
namespace TrackHigh
open ThreeSat Packet Radar Cascade TrackBatch TrackPower
open TrackPower.Window (GridOK Mat)
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open TrackMidpoint

def RowProp (M : ℕ → Cols.Pair) (b : Band) (r : ℕ → ℕ) (q : ℕ) (i z : ℕ) : Prop :=
  rowCheck M b r q i z = true

namespace Build
open Lean TrackBatch.Index.Build

def numEq (x y : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) x y
def refl (x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) x

def upper (id : String) (band : Band) (pilot := false) : CoreM Unit := do
  let t ← IO.monoMsNow
  let w := Name.str `TrackHigh ("W" ++ id)
  let src := Name.str `TrackSlope ("W" ++ id)
  let b := mkConst (Name.str `ThreeSat.Window ("band" ++ id))
  let s := band.s
  let M := mkConst `TrackMidpoint.rearColumns
  let bits ← readRaw (← readDefinition (w ++ `radWord))
  let r := Dense.digit 52 bits
  let Q ← readRaw (← readDefinition (src ++ `maxQ))
  let mut q := 0
  for l in [:s] do
    q := q + ((Dense.digit 32 Q l) <<< (128*l))
  let qname := w ++ `spreadQ
  let price := mkConst qname
  define qname (mkConst ``Nat) (nat q)
  let original := mkApp2 (mkConst ``spread) (nat s) (mkConst (src ++ `maxQ))
  prove (w ++ `spread_eq) (numEq price original) (refl price)
  IO.println s!"{w} packed prices in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  let mut cols : Array Cols.Column := #[]
  for j in [5:91] do
    let pair ← TrackMidpoint.Build.loadColumn true j
    cols := (cols.push (pair.re.take s)).push (pair.im.take s)
  let predicate := mkApp4 (mkConst ``RowProp) M b (mkConst (w ++ `rad)) price
  let mut rows : Array Nat := #[]
  let mut checked : Array Value := #[]
  let mut makeTime := 0
  let mut checkTime := 0
  for i in [(if pilot then 170 else 0):172] do
    let t0 ← IO.monoMsNow
    let x := weighted s q (cols[i]!.data false)
    let mut word := 0
    for j in [:i+1] do
      let y := cols[j]!.data true
      let h := formula band r i j (dot s i j x y)
      if h < -(2^63 : ℤ) || h ≥ 2^63 then
        throwError "matrix entry {i},{j} outside word"
      word := word + ((h+2^63).toNat <<< (64*j))
    let t1 ← IO.monoMsNow
    let name := Name.num (w ++ `H) i
    let pf ← certified name (mkConst ``Nat) (mkApp predicate (nat i)) (nat word) trueRefl
    checked := checked.push pf
    rows := rows.push word
    let t2 ← IO.monoMsNow
    makeTime := makeTime + (t1-t0)
    checkTime := checkTime + (t2-t1)
    if i % 16 == 15 || i == 171 || pilot then
      IO.println s!"{w} up to row {i+1}/172, proposals {makeTime} ms, checks {checkTime} ms"
      (← IO.getStdout).flush
  unless pilot do
    let H ← table (w ++ `H) (mkConst ``Nat) predicate checked
    let grid := mkApp (mkConst ``matrix) H.data
    Gram.Generation.generate (w ++ `gram) grid 172 (2^45) (2^32) rows

end Build
end TrackHigh
