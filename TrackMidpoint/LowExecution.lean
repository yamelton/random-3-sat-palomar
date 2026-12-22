module
public import TrackMidpoint.LowNumerators
import all TrackMidpoint.LowNumerators
public import TrackMidpoint.LowMatch
import all TrackMidpoint.LowMatch
@[expose] public section


/-! Verify all diagonal reads in one table proof. The joined list of
window stamps is then reduced just once. The second table contains
the 830 rows certified against the diagonal and all 525 tiles. -/
namespace TrackMidpoint.Low.Execution
open Lean TrackBatch Emit
set_option Elab.async false
set_option maxHeartbeats 0

def certifyFactors (group : Name) (d : Expr) (values : Array Nat) :
    CoreM (Array Factor) := do
  let t₀ ← IO.monoMsNow
  if values.size != 830 then throwError "expected 830 factors"
  let pred := mkApp (mkConst ``FactorOK) d
  let ty := mkConst ``Factor
  let label := group ++ `factors
  let mut out := #[]
  let mut xs := #[]
  for i in [:830] do
    let m ← Build.literal (← Index.Build.readDefinition (Shared.name i))
    let u : Factor := ⟨values[i]!, m*values[i]!⟩
    out := out.push u
    let id := Name.num label i
    let q := mkRawNatLit i
    let val := mkApp2 (mkConst ``Factor.mk) (mkRawNatLit u.d) (mkRawNatLit u.m)
    let pr := mkApp7 (mkConst ``Shared.bound) d q (mkConst id) (mkConst (Shared.name i)) (mkConst (Shared.name i ++ `ok))
      (Build.refl (mkConst ``Nat) (mkRawNatLit u.d))
      (Build.refl (mkConst ``Nat) (mkRawNatLit u.m))
    Build.declare id ty val
    xs := xs.push (⟨mkConst id,pr⟩ : Index.Build.Value)
  let _ ← Index.Build.table label ty pred xs
  IO.println s!"{group} checked {xs.size} factors in {(← IO.monoMsNow)-t₀}ms"
  (← IO.getStdout).flush
  return out


def rowProgram (group : Name) (i : Nat) := Name.num (group ++ `lines) (i%5)

def line (name : Name) (U : Array Factor) (a : Nat) : Expr := Id.run do
  let mut body := mkConst ``Bool.true
  for j in [:830] do
    let p := (a*5+j%5)*21+j/5/8
    let z := mkConst (Name.num (name ++ `tiles) p)
    let u := U[j]!
    let k := mkRawNatLit j
    let q := mkApp5 (mkBVar 0) k (mkRawNatLit u.d) (Build.tagged j u.m) z
      (mkRawNatLit (j/5%8))
    body := mkApp3 (mkBVar 1) k q body
  return mkLambda `step .default (mkConst ``Match.Step)
    (mkLambda `f .default (mkConst ``Program.Action) body)

def checkLine (name : Name) (U : Array Factor) (a : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let ty := mkConst ``Match.Line
  let target := rowProgram name a
  Build.declare target ty (line name U a)
  let want := mkApp4 (mkConst ``Match.line) (mkConst (name ++ `factors))
    (mkConst (name ++ `tiles)) (mkRawNatLit a) (mkRawNatLit 830)
  Build.prove (target ++ `ok) (Build.eq ty (mkConst target) want)
    (Build.refl ty (mkConst target))
  IO.println s!"{target}: verified in {(← IO.monoMsNow)-t}ms"

def generateRows (name : Name) (gap theta : Nat) (U : Array Factor)
    (W : Array Nat) (count : Nat := 830) : CoreM (Array Nat) := do
  let t₀ ← IO.monoMsNow
  let us := mkConst (name ++ `factors)
  let ws := mkConst (name ++ `tiles)
  let j := mkApp (mkConst ``Low.get) ws
  let pred := mkApp4 (mkConst ``RowOK) (mkRawNatLit gap) (mkRawNatLit theta) us j
  let label := name ++ `rows
  let mut out := #[]
  let mut xs := #[]
  for i in [:count] do
    if i < 5 then checkLine name U i
    let t ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    let z := testRow gap theta U W i
    out := out.push z
    let target := Name.num label i
    let prog := rowProgram name i
    let h := mkApp9 (mkConst ``Match.line_valid) (mkRawNatLit gap) (mkRawNatLit theta)
      us ws (mkRawNatLit i) (mkConst target) (mkConst prog) (mkConst (prog ++ `ok))
      Index.Build.trueRefl
    let tc ← IO.monoMsNow
    let x ← Index.Build.certified target (mkConst ``Nat) (mkApp pred (mkRawNatLit i))
      (Build.tagged i z) h
    xs := xs.push x
    if i < 3 || i % 64 == 63 || i+1 == count then
      IO.println s!"{target}: {tc-t}+{(← IO.monoMsNow)-tc}ms, elapsed {(← IO.monoMsNow)-t₀}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
      (← IO.getStdout).flush
  let _ ← Index.Build.table label (mkConst ``Nat) pred xs
  return out

end TrackMidpoint.Low.Execution
