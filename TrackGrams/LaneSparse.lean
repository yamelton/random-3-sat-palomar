module
public import TrackGrams.LaneBuild
import all TrackGrams.LaneBuild
@[expose] public section


/-! No matrix entry consults a score row outside the active dimension.
Keep omitted rows as the original expression and specialize only the
rows consumed by the certificate. -/
namespace TrackGrams.Lane.Sparse

def unused (e : ℕ → Trial) (t : ℕ) :=
  Nat.ble (e (Nat.div t 136)).frame.dim (Nat.mod t 17)

def test (e : ℕ → Trial) (u : ℕ → Column) (t : ℕ) (z : Score) :=
  cond (unused e t) true (resultTest e u t z)

def fill (e : ℕ → Trial) (u : ℕ → Column) (v : ℕ → Score) (t : ℕ) :=
  cond (unused e t) (result e u t) (v t)

theorem correct (e : ℕ → Trial) (u : ℕ → Column) (a b : ℕ) (v : ℕ → Score)
    (h : Table.Valid Score (test e u) a b v) :
    Table.Valid Score (resultTest e u) a b (fill e u v) := by
  intro i hi hj
  have hh := h i hi hj
  cases hu : unused e i with
  | false =>
    simp only [test,hu,cond_false] at hh
    simp only [fill,hu,cond_false,hh]
  | true =>
    simp [fill,hu,resultTest,matchesScore,Nat.beq_eq]

open Lean

def plan (cfg : Build.Config) : Table.Plan :=
  {scorePlan cfg with test:=mkApp2 (mkConst `TrackGrams.Lane.Sparse.test) cfg.trialExpr (Build.table columnPlan.tag)}

def propose (e : ℕ → Trial) (u : ℕ → Column) (i : ℕ) : CoreM Expr := do
  if unused e i then
    let z := mkRawNatLit 0
    return mkApp4 (mkConst `TrackGrams.Score.mk) z z z z
  scoreExpr e u i

def publish (cfg : Build.Config) (a b : ℕ) (v : Table.Packet) : CoreM Unit := do
  let p := scorePlan cfg
  let e := cfg.trialExpr
  let u := Build.table columnPlan.tag
  let tree := mkApp3 (mkConst `TrackGrams.Lane.Sparse.fill) e u v.tree
  let pf := mkApp6 (mkConst `TrackGrams.Lane.Sparse.correct) e u
    (mkRawNatLit a) (mkRawNatLit b) v.tree v.proof
  p.register a b (p.tag ++ `table) (p.tag ++ `valid) ⟨tree,pf⟩

def range (cfg : Build.Config) (a b : ℕ) : CoreM Unit := do
  let t ← IO.monoMsNow
  let e ← cfg.readTrial
  let u ← readColumns
  let v ← Table.build (plan cfg) (propose e u) a b
  publish cfg a b v
  IO.println s!"{cfg.entries} score rows checked in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

def all (cfg : Build.Config) := range cfg 0 (136*cfg.count)

def group (cfg : Build.Config) (a b : ℕ) : CoreM Unit := do
  let e ← cfg.readTrial
  let u ← readColumns
  (plan cfg).group (propose e u) a b

def finish (cfg : Build.Config) (cuts : List ℕ) : CoreM Unit := do
  publish cfg 0 (136*cfg.count) (← Table.gather (plan cfg) 0 (136*cfg.count) cuts)

#print axioms correct
end TrackGrams.Lane.Sparse
