module
public import TrackGrams.WinAngle
import all TrackGrams.WinAngle
public import TrackReference.WindowEnd
import all TrackReference.WindowEnd
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! The 52-bit radius proposals and their full kernel checks. -/
namespace TrackHigh
open ThreeSat Packet Radar Cascade TrackBatch TrackPower
open TrackPower.Window (GridOK Mat)
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

namespace Build
open Lean TrackReference.Windows TrackBatch.Index.Build

def emitCheck (name : Name) (formula : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ty := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) formula (bool true)
  prove name ty trueRefl
  IO.println s!"{name} in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def radius (id : String) (band : Band) : CoreM Unit := do
  let w := Name.str `TrackHigh ("W" ++ id)
  let src := Name.str `TrackReference ("W" ++ id)
  let b := mkConst (Name.str `ThreeSat.Window ("band" ++ id))
  let d := mkConst (src ++ `d)
  let rows ← TrackReference.Windows.Build.loadRows (src ++ `rows)
  unless rows.size == 166 do throwError "expected 166 rows"
  let mut word := 0
  let mut largest := 0
  for j in [:91] do
    let mut p := 0
    for row in rows do p := max p (row.atD j)
    let z := if j < 5 then 2^46 else root band p
    if z ≥ 2^52 then throwError "radius {id},{j} outside word"
    word := word + (z <<< (52*j))
    largest := max largest z
  IO.println s!"{w} largest radius {largest}"
  define (w ++ `radWord) (mkConst ``Nat) (nat word)
  let r := mkApp2 (mkConst ``Dense.digit) (nat 52) (mkConst (w ++ `radWord))
  define (w ++ `rad) (natTo (mkConst ``Nat)) r
  let f := mkApp3 (mkConst ``RadTest) b d (mkConst (w ++ `rad))
  emitCheck (w ++ `radTest) (mkApp2 (mkConst ``Gram.allBelow) f (nat 91))
  emitCheck (w ++ `angleTest) (mkApp2 (mkConst ``TrackHigh.angleTest) b d)

end Build
end TrackHigh
