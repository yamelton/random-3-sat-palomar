module
public import Shards.T007
import all Shards.T007
public import TrackPanels.Decimal
import all TrackPanels.Decimal
@[expose] public section


/-! Submit one row at a time to the kernel and transfer the resulting
conjunction back to the original definitions. The same accessibility
selector is used as in the main kernel reduction. -/
namespace TrackPanels
open Lean Conversion Conversion.WFConversion
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def rowTest (k i : ℕ) := readChecks k i && tickRow k i
def familyTest (k : ℕ) := familyOK (data k) (count k)
def shapeTest : Bool := decide (∀ j : Fin 256, SPA.Global.segmentTest (j+1) = true)

def Good (f : ℕ → ℕ → Bool) (k n : ℕ) : Prop := ∀ j<n, f k j=true
theorem start (f : ℕ → ℕ → Bool) (k : ℕ) : Good f k 0 := by simp [Good]
theorem grow (f : ℕ → ℕ → Bool) (k n : ℕ) (g : Good f k n) (h : f k n = true) :
    Good f k (n+1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
  · exact g j lt
  · exact h

abbrev Pick := ∀ p : Prop, p → p → p
theorem transfer (F : Pick → ℕ → ℕ → Bool) (q r : Pick) (k n : ℕ)
    (h : Good (F q) k n) : Good (F r) k n := h

def validFor (k : ℕ) (small : k=3 ∨ k=4) (fam : familyTest k=true)
    (rows : Good rowTest k (count k)) : Valid k :=
  ⟨small,Bool.and_eq_true_iff.mpr ⟨fam,List.all_eq_true.mpr (fun i hi =>
    (readChecks_eq k i) ▸ (Bool.and_eq_true_iff.mp (rows i (List.mem_range.mp hi))).1)⟩⟩

theorem ticksFor (k : ℕ) (rows : Good rowTest k (count k)) : tickFamily k=true :=
  List.all_eq_true.mpr fun i hi => (Bool.and_eq_true_iff.mp (rows i (List.mem_range.mp hi))).2

namespace Certifier

def prepare : CoreM Unit := do
  let env ← getEnv
  let mut done : NameMap Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod != `KernelReduction && mod != `Shards.Prepare then continue
    for ci in data.constants do
      if (`Lifted).isPrefixOf ci.name then
        done := done.insert (ci.name.replacePrefix `Lifted .anonymous) ci.name
  let (m,s) ← (visit `TrackPanels.rowTest).run {env,done}
  if m == `TrackPanels.rowTest then
    let ty := (← getConstInfo m).type
    addDecl (.defnDecl {
      name := `Lifted.TrackPanels.rowTest, levelParams := [],
      type := .forallE `q pickTy ty .default,
      value := .lam `q pickTy (mkConst m) .default,
      hints := .regular 1, safety := .safe })
  else unless m == `Lifted.TrackPanels.rowTest do throwError "Unexpected row predicate"
  for d in s.generated do addDecl d
  IO.println s!"Prepared {s.generated.size} definitions."
  (← IO.getStdout).flush

def lifted := mkConst `Lifted.TrackPanels.rowTest
def rows := mkApp lifted (pick 0)
def key (k i : Nat) := Name.num (Name.num `TrackPanels.rowChecked k) i

def check (name : Name) (expr : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  addDecl (.thmDecl {name,levelParams:=[],type:=yes expr,value:=reflTrue})
  IO.println s!"Proved {name} in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

def verify (k i : Nat) : CoreM Unit := do
  check (key k i) (mkApp2 rows (mkRawNatLit k) (mkRawNatLit i))

def finish (k n : Nat) (out : Name) : CoreM Unit := do
  let K := mkRawNatLit k
  let N := mkRawNatLit n
  let mut h := mkApp2 (mkConst `TrackPanels.start) rows K
  for i in [0:n] do
    h := mkApp5 (mkConst `TrackPanels.grow) rows K (mkRawNatLit i) h (mkConst (key k i))
  addDecl (.thmDecl {
    name:=out,levelParams:=[],
    type:=mkApp3 (mkConst `TrackPanels.Good) (mkConst `TrackPanels.rowTest) K N,
    value:=mkApp6 (mkConst `TrackPanels.transfer) lifted (pick 0) (pick 1) K N h})
  validate (← getEnv) out

def reuseShape : CoreM Unit := do
  addDecl (.thmDecl {
    name:=`TrackPanels.shapeChecked,levelParams:=[],type:=yes (mkConst `TrackPanels.shapeTest),
    value:=mkConst (K3Shards.key 7)})
  validate (← getEnv) `TrackPanels.shapeChecked

end Certifier
end TrackPanels
