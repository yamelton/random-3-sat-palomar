module
public import BypassLow.Decisions
import all BypassLow.Decisions
public import BypassLow.Substitution
import all BypassLow.Substitution
public import Shards.Prepare
import all Shards.Prepare
public import Joint.Verified
import all Joint.Verified
@[expose] public section


/-! Isolate only the decisions reachable from the new Paper proof. The
original checker supplies stable identifiers and individual kernel lemmas.
No projection from its full conjunction is used. As in Isolate, the kernel
checks every rebuilt declaration, including copied definitions. -/

open Lean Conversion
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace BypassLow.Reduction

structure Route where
  ns : Name
  skip : List Nat
  endpoint : Name
  columns : Nat

def base : Route := ⟨`BypassLow, [87,129], `low008, 7⟩
def extended : Route := ⟨`BypassNext, [87,96,129], `low013, 9⟩

def bothEnds : Route := ⟨`BypassEnds, [87,89,96,120,121,123,124,126,127,128,129], `low013, 9⟩

def wide : Route := ⟨`BypassWide, [87,89,93,96,120,121,123,124,126,127,128,129], `low013, 9⟩

def Route.highNS (route : Route) : Name :=
  if route.skip.contains 93 then `Bypass21 else `BypassHigh

def Route.priceNS (route : Route) : Name :=
  if route.skip.contains 96 then `BypassNext else `BypassLow

def Route.lowNS (route : Route) : Name :=
  if route.skip.contains 50 then `BypassFinite else route.priceNS

def leaves (n : Name) : CoreM (List Name) := do
  let .defnInfo d ← getConstInfo n | throwError "Expected Boolean definition {n}"
  bits d.value

/-- Reproduce the partition from KernelReduction.emit using the public
selection lists. The replay can thus import KernelReduction without exposing
the implementation of the array and range iterators to kernel conversion. -/
def remainingLeaves : CoreM (List Name) := do
  return (← leaves `Random3SAT.checker).filter fun bit =>
    let key := Isolate.releaseName bit
    !WFConversion.extra.contains key && !selected.contains key

def index : CoreM (List (Nat × Name)) := do
  let all ← leaves `Random3SAT.checker
  let rest ← remainingLeaves
  unless all.length == 129 && all.eraseDups.length == 129 && rest.length == 79 &&
      all.filter rest.contains == rest &&
      Isolate.releaseName all[86]! == "ThreeSat.Window.test00._nativeDecide_1_1" &&
      Isolate.releaseName all[88]! == "ThreeSat.Window.test22._nativeDecide_1_1" &&
      Isolate.releaseName all[92]! == "ThreeSat.Window.test21._nativeDecide_1_1" &&
      Isolate.releaseName all[95]! == "ThreeSat.Window.test01._nativeDecide_1_1" &&
      Isolate.releaseName all[122]! == "ThreeSat.Batch.certified._nativeDecide_1_1" &&
      Isolate.releaseName all[128]! == "ThreeSat.Profile.verify_prices._nativeDecide_1_1" do
    throwError "The original decision list has changed"
  return (List.range' 1 all.length).zip all

def remainingIndex (route : Route) : CoreM (List (Nat × Name)) := do
  let rest ← remainingLeaves
  return (← index).filter fun (i,n) => rest.contains n && !route.skip.contains i

/-- Identify a closed auxiliary proof and the exact Bool that it tested. -/
def nativeLeaf (n : Name) : CoreM (Name × TheoremVal) := do
  let .thmInfo info ← getConstInfo n | throwError "Expected a theorem {n}"
  let v := info.value
  unless v.isAppOfArity `of_decide_eq_true 3 && v.appArg!.isAppOfArity `CertifiedDecision.record 3 &&
      info.levelParams.isEmpty do throwError "Unexpected decision {n}"
  let .const t [] := v.appArg!.getAppArgs[0]! | throwError "Open decision {n}"
  return (t,info)

def checkProof (bit key : Name) : CoreM Expr := do
  let info ← getConstInfo key
  unless info.type == yes (mkConst bit) && info.levelParams.isEmpty do
    throwError "Proof {key} has the wrong type for {bit}"
  return mkConst key

/-- Replace only imported theorems using compiled decisions and definitions
depending on those theorems. All other references retain their original names. -/
def copy (source target : Name) (h condition : Expr)
    (terms : NameMap Expr) (copies : NameMap Name) (alt : Option Expr) : CoreM Unit := do
  let ci ← getConstInfo source
  let transform (e : Expr) := (e.replace fun node =>
    if let .const n ls := node then
      if let some pr := terms.find? n then some pr
      else if let some dest := copies.find? n then some (mkApp (mkConst dest ls) h)
      else none
    else none).abstract #[h]
  let ty := mkForall `checks .default condition (transform ci.type)
  let proof (v : Expr) := mkLambda `checks .default condition (transform v)
  match ci with
  | .thmInfo info =>
    addDecl <| .thmDecl {
      name := target, levelParams := ci.levelParams, type := ty, value := proof (alt.getD info.value) }
  | .defnInfo info =>
    addDecl <| .defnDecl {
      name := target, levelParams := ci.levelParams, type := ty,
      value := proof info.value, hints := info.hints, safety := .safe }
  | _ => throwError "Unexpected dependent declaration {source}"

inductive Bundle where
  | leaf (n : Name) (prop decision test : Expr)
  | both (a b : Bundle) (left right : Expr)

def Bundle.type : Bundle → Expr
  | .leaf _ p _ _ => p
  | .both _ _ p q => mkAnd p q

def Bundle.split (b : Bundle) (h : Expr) (acc : NameMap Expr) : NameMap Expr :=
  match b with
  | .leaf n _ _ _ => acc.insert n h
  | .both a b p q => b.split (mkApp3 (mkConst `And.right) p q h)
      (a.split (mkApp3 (mkConst `And.left) p q h) acc)

partial def form (names : Array Name) : CoreM Bundle := do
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
  let a ← form (names.extract 0 k)
  let b ← form (names.extract k names.size)
  return .both a b a.type b.type

/-- Assemble the conjunction of propositions directly from the individual
kernel-checked equivalences, avoiding conversion of a closed Boolean tree. -/
def Bundle.certify (proofs : NameMap Expr) : Bundle → CoreM Expr
  | .leaf _ p _ test => do
    let some h := proofs.find? test.constName! | throwError "Missing test {test}"
    return mkApp4 (mkConst `Iff.mp) (yes test) p (mkConst (decisionName test.constName!)) h
  | .both a b p q => do
    return mkApp4 (mkConst `And.intro) p q (← a.certify proofs) (← b.certify proofs)

def emit (route : Route) (rules : Substitution.Rules := []) : CoreM Unit := do
  let start ← IO.monoMsNow
  let root := route.ns ++ `paper
  let report ← Substitution.inventory rules #[root, route.ns ++ `value, route.ns ++ `equality]
  IO.println s!"Preparing {report.tests.size} original tests for {report.dependent.size} declarations."
  (← IO.getStdout).flush
  let baseline ← index
  let rest := (← remainingIndex route).map Prod.snd
  let skipped := baseline.filter fun x => route.skip.contains x.1
  let old ← remainingLeaves
  let nativeSkip := skipped.filter fun x => old.contains x.2
  unless skipped.map Prod.fst == route.skip && rest.length + nativeSkip.length == 79 do
    throwError "Unexpected retention partition"
  let code := route.ns ++ `remaining
  let formula := group rest.toArray
  addDecl <| .defnDecl {
    name := code, levelParams := [], type := mkConst `Bool,
    value := formula, hints := .regular 0, safety := .safe }
  let h := mkFVar (← mkFreshFVarId)
  let mut proofs ← separate formula h {}
  let mut direct := 0
  let mut wf := 0
  for (i,n) in baseline do
    if WFConversion.extra.contains (Isolate.releaseName n) then
      proofs := proofs.insert n (← checkProof n (WFConversion.target n))
      wf := wf + 1
    else if selected.contains (Isolate.releaseName n) then
      direct := direct + 1
      proofs := proofs.insert n (← checkProof n (.num `Conversion.proven direct))
    else unless route.skip.contains i || rest.contains n do
      throwError "Unclassified original decision {i}"
  unless wf == 9 && direct == 41 do throwError "Expected 50 original kernel proofs"
  let mut seen : NameSet := {}
  for n in report.tests do
    let (bit,_) ← nativeLeaf n
    if seen.contains bit then throwError "Repeated test {bit}"
    let some _ := proofs.find? bit | throwError "Unexpected reachable decision {bit}"
    seen := seen.insert bit
  for (i,n) in baseline do
    if seen.contains n == route.skip.contains i then throwError "Unexpected membership for ID {i} ({n})"
  let b ← form report.tests
  let condition := route.ns ++ `testHypotheses
  let passed := route.ns ++ `retained
  addDecl <| .defnDecl {
    name := condition, levelParams := [], type := mkSort .zero,
    value := b.type, hints := .regular 0, safety := .safe }
  let link ← b.certify proofs
  addDecl <| .thmDecl {
    name := passed, levelParams := [],
    type := mkForall `checks .default (yes (mkConst code)) (mkConst condition),
    value := mkLambda `checks .default (yes (mkConst code)) (link.abstract #[h]) }
  IO.println s!"Established input implication after {(← IO.monoMsNow)-start} ms."
  (← IO.getStdout).flush
  let terms := b.split (mkApp (mkConst passed) h) {}
  let mut copies : NameMap Name := {}
  let result := route.ns ++ `paper_of_remaining
  for n in report.dependent, pos in [:report.dependent.size] do
    let dest := if n == root then result else route.ns ++ `Checked ++ n
    let t ← IO.monoMsNow
    copy n dest h (yes (mkConst code)) terms copies (← Substitution.replacement (← getEnv) rules n)
    let dt := (← IO.monoMsNow)-t
    if dt > 1000 || pos%25 == 0 then
      IO.println s!"Declaration {pos+1}/{report.dependent.size} {n} in {dt} ms, {(← IO.monoMsNow)-start} elapsed."
      (← IO.getStdout).flush
    copies := copies.insert n dest
  validate (← getEnv) code
  validate (← getEnv) result
  if !rules.isEmpty then
    let (_,r) := ((ReplayDependencies.collect result).run (← getEnv)).run {}
    for (n,_) in rules do
      if r.visited.contains n then throwError "Original theorem {n} still used"
  IO.println s!"Inherited {report.tests.size} original decisions, discharged {report.tests.size-rest.length}, retained {rest.length}."
  IO.println s!"Replaced IDs {route.skip} by the alternate proof."

def pendingEvidence (route : Route) (rest : List Name) : CoreM (NameMap Expr) := do
  let report ← Isolate.inventory #[route.ns ++ `paper]
  let mut proofs : NameMap Expr := {}
  for n in report.tests do
    let (bit,info) ← nativeLeaf n
    if !rest.contains bit then continue
    let e := mkApp2 (mkConst `decide_eq_true_iff) info.type info.value.getAppArgs[1]!
    let pr := mkApp4 (mkConst `Iff.mpr) (yes (mkConst bit)) info.type e (mkConst n)
    proofs := proofs.insert bit pr
  return proofs

def assemble (route : Route) (proved pending : List Nat) : CoreM Unit := do
  let available := proved.filter fun i => !route.skip.contains i
  let expected := pending.filter fun i => !route.skip.contains i
  let xs ← remainingIndex route
  let rest := xs.filter fun x => !available.contains x.1
  unless available.eraseDups.length == available.length &&
      rest.map Prod.fst == expected && rest.length + available.length == xs.length do
    throwError "Snapshot does not partition the retained tests"
  let .defnInfo d ← getConstInfo (route.ns ++ `remaining) | throwError "Missing reduced Boolean"
  let mut proofs : NameMap Expr := {}
  for i in available do
    let some n := xs.lookup i | throwError "Unexpected proof ID {i}"
    proofs := proofs.insert n (← checkProof n (K3Shards.key i))
  let names := rest.map Prod.snd
  let formula := if names.isEmpty then mkConst `Bool.true else group names.toArray
  let code := route.ns ++ `pending
  addDecl <| .defnDecl {
    name := code, levelParams := [], type := mkConst `Bool,
    value := formula, hints := .regular 0, safety := .safe }
  let needed := yes (mkConst code)
  if !names.isEmpty then proofs ← separate formula (mkBVar 0) proofs
  let value ← combine d.value proofs
  let imp := route.ns ++ `recover
  addDecl <| .thmDecl {
    name := imp, levelParams := [],
    type := .forallE `h needed (yes (mkConst d.name)) .default,
    value := .lam `h needed value .default }
  validate (← getEnv) imp
  let passed ← if names.isEmpty then pure reflTrue else combine formula (← pendingEvidence route names)
  addDecl <| .thmDecl {
    name := route.ns ++ `pending_passes, levelParams := [], type := needed, value := passed }
  IO.println s!"Kernel proofs for {129-route.skip.length-expected.length}/{129-route.skip.length} inherited IDs. Compiled decisions {expected}."
  IO.println s!"Replacement: 249 x {route.columns} two-row subtotals and {route.columns} budget comparisons."

end BypassLow.Reduction

