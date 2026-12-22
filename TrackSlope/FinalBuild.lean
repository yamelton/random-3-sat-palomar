module
public import TrackPower.Path
import all TrackPower.Path
public import TrackMidpoint.FrontColumns
import all TrackMidpoint.FrontColumns
public import TrackTint.Blocks
import all TrackTint.Blocks
@[expose] public section


/-! Final contraction on each of the 166 rows. Each check multiplies
a prefix of the two published front columns by the reversed tapes,
then compares every signed result to a 64-bit digit with bias 2^62. -/
namespace TrackSlope.Final
open TrackPower TrackPower.Window TrackMidpoint TrackBatch
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def test (M : ℕ → Cols.Pair) (r : ℕ) (t : ℕ → Duet) (i z j : ℕ) :=
  let v := finalStep M r t i j
  Nat.beq (loss 62 v) 0 && Nat.beq (Dense.digit 64 z j) (offset 62 v)

def Row (M : ℕ → Cols.Pair) (r : ℕ) (t : ℕ → Duet) (i z : ℕ) :=
  TrackTint.run (test M r t i z) 0 91 = true

theorem ok (M : ℕ → Cols.Pair) (r : ℕ) (t : ℕ → Duet) (q : ℕ → ℕ)
    (h : Index.Segment (Row M r t) 0 166 q) : FinalOK M r t (Dense.lane q) := by
  intro i hi j hj
  have hx := Index.atIndex h i hi
  let f := test M r t i (q i)
  have he : TrackTint.All f 91 := TrackTint.append f 0 91 (TrackTint.init f) hx
  simpa only [f,test,Bool.and_eq_true,Nat.beq_eq,Dense.lane] using he j hj

namespace Build
open Lean Index.Build

def propose (p : Cols.Pair) (r : ℕ) (t : Array Duet) : ℕ := Id.run do
  let x := takeCol (fun _ => p) r 0
  let mut z := 0
  for y in t, j in [0:t.size] do
    let d := divide (deltaProd r x y)
    z := z + (offset 62 d <<< (64*j))
  return z

def loadTapes (nm : Name) : CoreM (Array Duet) := do
  let mut t := #[]
  for j in [0:91] do
    let v ← readDefinition (.num nm j)
    let #[_,_,x,y] := v.getAppArgs | throwError "Expected paired data in tape {nm} {j}."
    t := t.push (← TrackMidpoint.Build.rowData x,← TrackMidpoint.Build.rowData y)
  return t

def build (scope : Name) (r : ℕ) (rExpr : Expr) (rows : ℕ := 166) : CoreM Unit := do
  let start ← IO.monoMsNow
  let tapes := scope ++ `tapes
  let xs ← loadTapes tapes
  let words := scope ++ `dualWords
  let m := mkConst ``TrackMidpoint.frontColumns
  let t := mkConst tapes
  let P := mkApp3 (mkConst ``TrackSlope.Final.Row) m (nat r) t
  let ty := mkConst ``Nat
  let mut values := #[]
  for i in [0:rows] do
    let p ← TrackMidpoint.Build.loadColumn false i
    let z := propose p r xs
    let v ← certified (.num words i) ty (mkApp P (nat i)) (nat z) trueRefl
    values := values.push v
    if i == 0 || i%32 == 31 || i+1 == rows then
      IO.println s!"{words}: {i+1}/{rows} checked in {(← IO.monoMsNow)-start}ms."
      (← IO.getStdout).flush
  let _ ← table words ty P values
  let dual := scope ++ `dual
  define dual (mkConst ``TrackPower.Window.Mat) (mkApp (mkConst ``Dense.lane) (mkConst words))
  if rows == 166 then
    let goal := mkApp4 (mkConst ``TrackPower.Window.FinalOK) m rExpr t (mkConst dual)
    let proof := mkApp5 (mkConst ``TrackSlope.Final.ok) m (nat r) t (mkConst words) (mkConst (words ++ `ok))
    prove (scope ++ `final_ok) goal proof

def band (tag : String) (r : ℕ) : CoreM Unit := do
  let scope := Name.str `TrackPower ("W" ++ tag)
  let b := mkConst (Name.str `ThreeSat.Window ("band" ++ tag))
  let re := mkApp (mkConst ``ThreeSat.Cascade.Band.r) b
  build scope r re

end Build
#print axioms ok
end TrackSlope.Final
