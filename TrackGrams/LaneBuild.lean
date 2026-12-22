module
public import TrackGrams.LaneMatrix
import all TrackGrams.LaneMatrix
@[expose] public section

namespace TrackGrams.Lane
open TrackBatch Radix Finset
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open Lean SPA SPA.Global

def columnPlan : Table.Plan :=
  ⟨`TrackGrams.WideColumns,mkConst `TrackGrams.Lane.Column,
    mkApp (mkConst `TrackGrams.Lane.columnTest) (Build.table `TrackGrams.RawAverages)⟩

def makeColumn (a : ℕ → Averages) (i : ℕ) : CoreM Expr := do
  let z := col a i
  return mkApp3 (mkConst `TrackGrams.Lane.Column.mk)
    (mkRawNatLit z.sign) (mkRawNatLit z.low) (mkRawNatLit z.high)

def buildColumns : CoreM Unit := do
  let a ← Build.readTable 1632 (Averages.mk 0 0 0 0 0) fun n => do
    let #[p,q,s,l,h] ← Readback.numbers (AverageData.plan.valueKey n) | throwError s!"Averages {n}"
    return ⟨p,q,s,l,h⟩
  columnPlan.all (makeColumn a) 6144

def readColumns : CoreM (Nat → Column) :=
  Build.readTable 6144 (Column.mk 0 0 0) fun i => do
    let #[s,l,h] ← Readback.numbers (columnPlan.valueKey i) | throwError s!"Column {i}"
    return ⟨s,l,h⟩

def scorePlan (cfg : Build.Config) : Table.Plan :=
  ⟨cfg.entries ++ `Packed,mkConst `TrackGrams.Score,
    mkApp2 (mkConst `TrackGrams.Lane.resultTest) cfg.trialExpr (Build.table columnPlan.tag)⟩

def scoreExpr (e : Nat → Trial) (u : Nat → Column) (i : Nat) : CoreM Expr := do
  let y := result e u i
  return mkApp4 (mkConst `TrackGrams.Score.mk)
    (mkRawNatLit y.ll) (mkRawNatLit y.lr) (mkRawNatLit y.hl) (mkRawNatLit y.hr)

def buildScores (cfg : Build.Config) : CoreM Unit := do
  let e ← cfg.readTrial
  let u ← readColumns
  (scorePlan cfg).all (scoreExpr e u) (136*cfg.count)

def buildSome (cfg : Build.Config) (a b : Nat) : CoreM Unit := do
  let e ← cfg.readTrial
  let u ← readColumns
  (scorePlan cfg).group (scoreExpr e u) a b

def readScores (cfg : Build.Config) : CoreM (Nat → Score) :=
  Build.readTable (136*cfg.count) zero fun i => do
    let #[a,b,c,d] ← Readback.numbers ((scorePlan cfg).valueKey i) | throwError s!"Score {i}"
    return ⟨a,b,c,d⟩

def makeEntry (e : Nat → Trial) (y : Nat → Score) (i : Nat) : CoreM Expr := do
  let p := i/153
  let r := rowNumber (i%153) 16
  let c := i%153-triangle r 0
  let a := if r < (e p).frame.dim then (compute (e p) y p r c 8).score.value else SPA.zero
  return mkApp2 (mkConst `TrackGrams.RawEntry.mk)
    (mkRawNatLit (a.lo+bias640).toNat) (mkRawNatLit (a.hi+bias640).toNat)

def plan (cfg : Build.Config) : Table.Plan :=
  {cfg.matrixPlan with
    test:=mkApp2 (mkConst `TrackGrams.Lane.test) cfg.trialExpr (Build.table (scorePlan cfg).tag)}

def proveLe (x y : ℕ) :=
  mkApp3 (mkConst `Nat.le_of_ble_eq_true) (mkRawNatLit x) (mkRawNatLit y) Table.reflTrue

def buildMatrix (cfg : Build.Config) : CoreM Unit := do
  let t ← IO.monoMsNow
  let e ← cfg.readTrial
  let y ← readScores cfg
  let n := 153*cfg.count
  let p := cfg.matrixPlan
  let v ← Table.build (plan cfg) (makeEntry e y) 0 n
  let pf := mkAppN (mkConst `TrackGrams.Lane.transfer)
    #[cfg.runExpr,mkConst `TrackGrams.catalog,Build.table columnPlan.tag,
      Build.table (scorePlan cfg).tag,mkRawNatLit cfg.count,
      mkConst (columnPlan.tag ++ `valid),proveLe cfg.T 12,mkConst ((scorePlan cfg).tag ++ `valid),
      mkRawNatLit 0,mkRawNatLit n,proveLe n n,v.tree,v.proof]
  p.register 0 n (p.tag ++ `table) (p.tag ++ `valid) {v with proof:=pf}
  IO.println s!"{p.tag} {n} entries in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

end TrackGrams.Lane
