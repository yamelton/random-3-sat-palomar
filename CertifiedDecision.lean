module
public import Lean
public meta import Lean.Meta.Native
public section

/-!
Preserve the named Bool tests consumed by the certificate generators.
The native proof is provisional. Isolate replaces each marked lemma with a
hypothesis, and the final proof supplies independent proofs of those tests.
-/
open Lean Meta Elab Tactic

theorem CertifiedDecision.record (a b : Bool) (h : a = b) : a = b := h

elab "record_decision" : tactic => withMainContext do
  let goal ← getMainGoal
  let p ← instantiateMVars (← goal.getType)
  let d ← mkDecide p
  let name ← Term.mkAuxName `_nativeDecide
  let levels := (collectLevelParams {} p).params.toList
  addDecl (.defnDecl {
    name := name, levelParams := levels, type := mkConst ``Bool,
    value := d, hints := .abbrev, safety := .safe })
  let .success proof ← nativeEqTrue `native_decide d (axiomDeclRange? := (← getRef))
    | throwError "finite check failed"
  let us := levels.map Level.param
  let tagged := mkApp3 (mkConst ``CertifiedDecision.record) (mkConst name us)
    (mkConst ``Bool.true) proof
  let pf := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! tagged
  let lemmaName ← withOptions (Elab.async.set · false) do
    mkAuxLemma levels p pf
  goal.assign (mkConst lemmaName us)
  replaceMainGoal []
