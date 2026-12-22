module
public import Isolate
import all Isolate
public section


/-! Traverse a proof with a list of theorem substitutions.
Every proposed substitution and every affected declaration is subsequently
checked at the type of the original theorem, with the same test hypothesis. -/

namespace BypassLow.Substitution
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev Rules := List (Name × Name)

private def internal (env : Environment) (modules : Array Name) (n : Name) : Bool :=
  if let some i := env.getModuleIdxFor? n then
    let m := modules[i]!.getRoot
    !([`Mathlib,`Lean,`Init,`Std,`Aesop,`Batteries,`Qq,`Plausible,`ProofWidgets].contains m)
  else false

/-- A replacement is a closed theorem constant of the original arity. The
kernel checks its type when the original declaration is reconstructed. -/
def replacement (env : Environment) (rules : Rules) (n : Name) : CoreM (Option Expr) := do
  let some key := rules.lookup n | return none
  let some (.thmInfo a) := env.toKernelEnv.find? n | throwError "Expected theorem {n}"
  let some (.thmInfo b) := env.toKernelEnv.find? key | throwError "Expected theorem {key}"
  unless a.levelParams.length == b.levelParams.length do
    throwError "Universe arity mismatch between {n} and {key}"
  return some (mkConst key (a.levelParams.map Level.param))

private partial def visit (env : Environment) (modules : Array Name) (rules : Rules) (n : Name) :
    StateT Isolate.Inventory CoreM Unit := do
  if (← get).seen.contains n || !internal env modules n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := env.toKernelEnv.find? n | throwError "Missing declaration {n}"
  let alt ← replacement env rules n
  let deps := match alt with
    | none => ci.getUsedConstantsAsSet
    | some e => ci.type.getUsedConstantsAsSet.insert e.constName!
  let mut changed := alt.isSome
  for d in deps do
    visit env modules rules d
    if (← get).tainted.contains d then changed := true
  if deps.contains `CertifiedDecision.record then
    unless (if let .thmInfo _ := ci then true else false) && ci.levelParams.isEmpty && !changed do
      throwError "Unexpected native proof {n}"
    modify fun s => {s with tests := s.tests.push n, tainted := s.tainted.insert n}
  else if changed then
    modify fun s => {s with dependent := s.dependent.push n, tainted := s.tainted.insert n}

def inventory (rules : Rules) (roots : Array Name) : CoreM Isolate.Inventory := do
  if rules.isEmpty then return ← Isolate.inventory roots
  let env ← getEnv
  unless (rules.map Prod.fst).eraseDups.length == rules.length do
    throwError "Duplicate source in substitution list"
  let (_, report) ← (roots.forM (visit env env.header.moduleNames rules)).run {}
  for (n,k) in rules do
    if report.seen.contains n then
      unless report.tainted.contains n && report.seen.contains k do
        throwError "Substitution incomplete for {n} → {k}"
      IO.println s!"Replacing theorem {n} with {k}."
  return report

end BypassLow.Substitution
