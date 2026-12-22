module
public import Lean
public section


/-!
Expose all of the finite checks used in one theorem.

For each auxiliary proof built by native_decide, keep its closed statement
as one conjunct of a condition. Abstract over a proof of the condition in
every declaration that uses one of those auxiliary proofs. All generated
proofs go through Lean.addDecl. The source theorem is left untouched.
-/

open Lean
namespace Isolate

structure Inventory where
  tests : Array Name := #[]
  dependent : Array Name := #[]
  seen : NameSet := {}
  tainted : NameSet := {}

private def project (env : Environment) (modules : Array Name) (n : Name) : Bool :=
  if let some i := env.getModuleIdxFor? n then
    let m := modules[i]!.getRoot
    !([`Mathlib,`Lean,`Init,`Std,`Aesop,`Batteries,`Qq,`Plausible,`ProofWidgets].contains m)
  else false

private partial def visit (env : Environment) (modules : Array Name) (n : Name) :
    StateT Inventory CoreM Unit := do
  if (← get).seen.contains n || !project env modules n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := env.toKernelEnv.find? n | throwError "Missing declaration {n}"
  let deps := ci.getUsedConstantsAsSet
  let mut changed := false
  for d in deps do
    visit env modules d
    if (← get).tainted.contains d then changed := true
  if deps.contains `CertifiedDecision.record then
    unless (if let .thmInfo _ := ci then true else false) && ci.levelParams.isEmpty && !changed do
      throwError "Unexpected native proof {n}"
    modify fun s => {s with tests := s.tests.push n, tainted := s.tainted.insert n}
  else if changed then
    modify fun s => {s with dependent := s.dependent.push n, tainted := s.tainted.insert n}

def inventory (roots : Array Name) : CoreM Inventory := do
  let env ← getEnv
  let (_, report) ← (roots.forM (visit env env.header.moduleNames)).run {}
  logInfo m!"Found {report.tests.size} closed tests and {report.dependent.size} dependent declarations."
  return report

private inductive Bundle where
  | leaf (n : Name) (prop decision test : Expr)
  | both (a b : Bundle) (left right : Expr)

private def Bundle.type : Bundle → Expr
  | .leaf _ p _ _ => p
  | .both _ _ p q => mkAnd p q

private def Bundle.proof : Bundle → Expr
  | .leaf n _ _ _ => mkConst n
  | .both a b p q => mkApp4 (mkConst `And.intro) p q a.proof b.proof

private def Bundle.split (b : Bundle) (h : Expr) (acc : NameMap Expr) : NameMap Expr :=
  match b with
  | .leaf n _ _ _ => acc.insert n h
  | .both a b p q => b.split (mkApp3 (mkConst `And.right) p q h)
      (a.split (mkApp3 (mkConst `And.left) p q h) acc)

private partial def group (names : Array Name) : CoreM Bundle := do
  if names.size == 0 then throwError "No computations"
  if names.size == 1 then
    let n := names[0]!
    let .thmInfo info ← getConstInfo n | throwError "Expected theorem {n}"
    let v := info.value
    unless v.isAppOfArity `of_decide_eq_true 3 && v.appArg!.isAppOfArity `CertifiedDecision.record 3 do
      throwError "Unexpected native decision {n}"
    let test := v.appArg!.getAppArgs[0]!
    unless test.isConst do throwError "Expected a constant Bool test at {n}"
    return .leaf n info.type v.getAppArgs[1]! test
  let k := names.size / 2
  let a ← group (names.extract 0 k)
  let b ← group (names.extract k names.size)
  return .both a b a.type b.type

theorem pair_spec (a b : Bool) (p q : Prop)
    (ha : a = true ↔ p) (hb : b = true ↔ q) :
    (a && b) = true ↔ p ∧ q :=
  Bool.and_eq_true_iff.trans (and_congr ha hb)

-- Recover the very same closed Bool expressions used by native_decide.
-- The equivalence with the conjunction uses only decide_eq_true_iff.
private def Bundle.bits : Bundle → Expr × Expr
  | .leaf _ p d test => (test, mkApp2 (mkConst `decide_eq_true_iff) p d)
  | .both a b p q =>
    let (u,hu) := a.bits
    let (v,hv) := b.bits
    (mkApp2 (mkConst `Bool.and) u v, mkApp6 (mkConst `Isolate.pair_spec) u v p q hu hv)

private def copy (source target : Name) (h : Expr) (condition : Expr)
    (terms : NameMap Expr) (copies : NameMap Name) : CoreM Unit := do
  let ci ← getConstInfo source
  let transform (e : Expr) := (e.replace fun node =>
    if let .const n ls := node then
      if let some x := terms.find? n then some x
      else if let some newName := copies.find? n then some (mkApp (mkConst newName ls) h)
      else none
    else none).abstract #[h]
  let ty := mkForall `checks .default condition (transform ci.type)
  let proof (v : Expr) := mkLambda `checks .default condition (transform v)
  match ci with
  | .thmInfo info =>
    addDecl <| .thmDecl {
      name := target, levelParams := ci.levelParams,
      type := ty, value := proof info.value}
  | .defnInfo info =>
    addDecl <| .defnDecl {
      name := target, levelParams := ci.levelParams,
      type := ty, value := proof info.value, hints := info.hints, safety := .safe}
  | _ => throwError "Unexpected declaration type at {source}"

private def clean (n : Name) : CoreM Unit := do
  for a in ← collectAxioms n do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a} in {n}"

/-- Abstract the auxiliary proofs as a balanced conjunction. Verify both
the conjunction and the resulting theorem against the standard axiom list. -/
def isolate (root condition certificate result code codeSpec : Name) : CoreM Unit := do
  let report ← inventory #[root]
  let b ← group report.tests
  let h := mkFVar (← mkFreshFVarId)
  let terms := b.split h {}
  let mut copies : NameMap Name := {}
  addDecl <| .defnDecl {
    name := condition, levelParams := [], type := mkSort .zero,
    value := b.type, hints := .regular 0, safety := .safe}
  clean condition
  addDecl <| .thmDecl {
    name := certificate, levelParams := [],
    type := mkConst condition, value := b.proof}
  for n in report.dependent do
    let dest := if n == root then result else `IsolatedProof ++ n
    copy n dest h (mkConst condition) terms copies
    copies := copies.insert n dest
  clean result
  let (bits,proof) := b.bits
  addDecl <| .defnDecl {
    name := code, levelParams := [], type := mkConst `Bool,
    value := bits, hints := .regular 0, safety := .safe}
  let passed := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) (mkConst code) (mkConst `Bool.true)
  addDecl <| .thmDecl {
    name := codeSpec, levelParams := [],
    type := mkApp2 (mkConst `Iff) passed (mkConst condition), value := proof}
  clean code
  clean codeSpec

end Isolate

/- Traverse the kernel environment, including temporary declarations that
   have not been exported. The conversion audit needs both the set of
   dependencies and the list of axioms. -/
namespace ReplayDependencies

structure Report where
  visited : NameSet := {}
  axioms : Array Name := #[]

partial def collect (n : Name) : ReaderT Environment (StateM Report) Unit := do
  if (← get).visited.contains n then return
  modify fun r => { r with visited := r.visited.insert n }
  let some info := (← read).toKernelEnv.find? n
    | modify fun r => { r with axioms := r.axioms.push n }
  if let .axiomInfo _ := info then
    modify fun r => { r with axioms := r.axioms.push n }
  for dep in info.getUsedConstantsAsSet do collect dep

end ReplayDependencies
