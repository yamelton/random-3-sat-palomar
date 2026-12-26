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
  let width := Name.str `TrackPower ("W" ++ id) ++ `priceWidth
  let s ← readRaw (← readDefinition width)
  unless 0 < s && s ≤ band.s do throwError "Invalid high matrix width {s}"
  let short := mkApp2 (mkConst ``takeBand) b (nat s)
  let M := mkConst `TrackMidpoint.rearColumns
  let bits ← readRaw (← readDefinition (w ++ `radWord))
  let r := Dense.digit 52 bits
  let Q ← readRaw (← readDefinition (src ++ `maxQ))
  unless Q >>> (32*s) == 0 do throwError "Nonzero price beyond {s}"
  let mut q := 0
  for l in [:s] do
    q := q + ((Dense.digit 32 Q l) <<< (128*l))
  let qname := w ++ `spreadQ
  let price := mkConst qname
  define qname (mkConst ``Nat) (wordExpr q)
  let original := mkApp2 (mkConst ``spread) (nat s) (mkConst (src ++ `maxQ))
  prove (w ++ `spread_eq) (numEq price original) (refl price)
  IO.println s!"{w} packed prices in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  let mut cols : Array Cols.Column := #[]
  for j in [5:91] do
    let pair ← TrackMidpoint.Build.loadColumn true j
    cols := (cols.push (pair.re.take s)).push (pair.im.take s)
  -- Each column is reused by up to 172 proposals. The row equations
  -- below recompute the exact product independently of this cache.
  let k := s/4
  let n := 2*k
  let right := cols.mapIdx fun j c =>
    if 4*k == s && Paired.paired (imaginary j) n c.rev then
      some (Paired.data (Paired.weave k (Reblock.odd 128 n c.rev)))
    else none
  let predicate := mkApp4 (mkConst ``RowProp) M short (mkConst (w ++ `rad)) price
  let mut rows : Array Nat := #[]
  let mut checked : Array Value := #[]
  let mut makeTime := 0
  let mut checkTime := 0
  for i in [(if pilot then 170 else 0):172] do
    let t0 ← IO.monoMsNow
    let x := weighted s q (cols[i]!.data false)
    let plus := Paired.data (Paired.weave k (Paired.merge false n x.word))
    let minus := Paired.data (Paired.weave k (Paired.merge true n x.word))
    let mut word := 0
    for j in [:i+1] do
      let d := match right[j]! with
        | some y =>
          let a := bif imaginary j then minus else plus
          flipSign i (flipSign j (Radix.inner 128 n (2^64) (2^47) a y))
        | none => dot s i j x (cols[j]!.data true)
      let h := formula band r i j d
      if h < -(2^63 : ℤ) || h ≥ 2^63 then
        throwError "matrix entry {i},{j} outside word"
      word := word + ((h+2^63).toNat <<< (64*j))
    let t1 ← IO.monoMsNow
    let name := Name.num (w ++ `H) i
    if pilot then
      let _ ← certified name (mkConst ``Nat) (mkApp predicate (nat i)) (nat word) trueRefl
    else
      define name (mkConst ``Nat) (nat word)
      checked := checked.push ⟨mkConst name,trueRefl⟩
    rows := rows.push word
    makeTime := makeTime + (t1-t0)
    checkTime := checkTime + ((← IO.monoMsNow)-t1)
  unless pilot do
    -- Several adjacent rows use the same reversed spectral columns.
    let start ← IO.monoMsNow
    let H ← blockTable (w ++ `H) (mkConst ``Nat) predicate checked 8
    checkTime := checkTime + ((← IO.monoMsNow)-start)
    IO.println s!"{w} 172 rows: proposals {makeTime} ms, checks {checkTime} ms"
    (← IO.getStdout).flush
    let grid := mkApp (mkConst ``matrix) H.data
    Gram.Generation.generate (w ++ `gram) grid 172 (2^45) (2^32) rows

end Build
end TrackHigh
