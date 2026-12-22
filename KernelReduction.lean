module
public import Reduction
import all Reduction
public meta import Reduction
@[expose] public section


/-!
Derive the main theorems while retaining fewer externally evaluated
checks. The definitions and proofs are submitted to Lean.addDecl.
This module is optional and intended for the default input mode.
-/

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

/- The following proof uses kernel conversion for a fixed subset of
the closed tests. No compiler axiom is used for these equalities.
The remaining tests form a smaller balanced conjunction. -/
namespace Conversion

open Lean

namespace WFConversion

def extra : List String := [
  "SPA.Global.Reference.weight_data._nativeDecide_1_2",
  "SPA.SiteQuadrature.constants_valid._nativeDecide_1_1",
  "SurveyPropagation.Fourier.orbit_alias._nativeDecide_1_1",
  "SPA.Global.Grid.gridExp_contains._nativeDecide_1_1",
  "_private.SPAnalysis.ResidualScalars.0.SPA.MomentQuadrature.checked_factors._nativeDecide_1_1",
  "_private.SPAnalysis.PrintedPanels.0.SurveyPropagation.TrialLaw.three_faces._nativeDecide_1_1",
  "_private.SPAnalysis.PrintedPanels.0.SurveyPropagation.TrialLaw.four_faces._nativeDecide_1_1",
  "_private.SurveyLink.Panel.0.ThreeSat.Link.inclusion_ok._nativeDecide_1_1",
  "_private.SurveyLink.Stationary.0.ThreeSat.Link.faces_ok._nativeDecide_1_1"]
structure State where
  env : Environment
  done : NameMap Name := {}
  generated : Array Declaration := #[]

abbrev M := StateT State IO

def push (d : Declaration) : M Unit := do
  let env := (← get).env
  match env.addDeclCore 0 8192 d (cancelTk? := none) (doCheck := true) with
  | .error e => throw <| IO.userError s!"Failed {d.getNames}: {← (e.toMessageData {}).toString}"
  | .ok next => modify fun s =>
    {s with env := Environment.ofKernelEnv next.toKernelEnv, generated := s.generated.push d}

def pickTy : Expr :=
  .forallE `p (.sort .zero)
    (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.bvar 2) .default) .default) .default

def pick (i : Nat) : Expr :=
  .lam `p (.sort .zero)
    (.lam `a (.bvar 0) (.lam `b (.bvar 1) (.bvar i) .default) .default) .default

/- To expose recursion under a well-foundedness proof, let a proof
q : ∀ P : Prop, P → P → P select which proof of accessibility to use.
With the first projection this is Lean's original WellFounded.fix.
With the second, the first 100000 calls have explicit Acc.intro proofs.
After that we fall back to the original proof. The result always has
the same type. The kernel checks the bridge to each original test. -/
def accessible (u : Level) (α r h : Expr) : Expr :=
  let ty := mkApp2 (mkConst `Acc [u]) α r
  let all := Expr.forallE `x α (mkApp (ty.liftLooseBVars 0 1) (.bvar 0)) .default
  let motive := Expr.lam `n (mkConst `Nat) (all.liftLooseBVars 0 1) .default
  let first := mkApp3 (mkConst `WellFounded.apply [u]) α r h
  let step := Expr.lam `n (mkConst `Nat)
    (.lam `f (all.liftLooseBVars 0 1)
      (.lam `x (α.liftLooseBVars 0 2)
        (mkApp4 (mkConst `Acc.intro [u]) (α.liftLooseBVars 0 3) (r.liftLooseBVars 0 3)
          (.bvar 0) (.lam `y (α.liftLooseBVars 0 3)
            (.lam `p (mkApp2 (r.liftLooseBVars 0 4) (.bvar 0) (.bvar 1))
              (mkApp (.bvar 3) (.bvar 1)) .default) .default)) .default) .default) .default
  mkApp4 (mkConst `Nat.rec [.zero]) motive first step (mkRawNatLit 100000)

def init : M Unit := do
  let some (.defnInfo d) := (← get).env.toKernelEnv.find? `WellFounded.fix
    | throw <| IO.userError "missing WellFounded.fix"
  let [u,v] := d.levelParams.map Level.param | throw <| IO.userError "fix universes"
  let q := mkFVar ⟨`certParam⟩
  let body := d.value.replace fun e => Id.run do
    if !e.isAppOfArity `WellFounded.apply 4 then return none
    let #[α, r, h, x] := e.getAppArgs | return none
    let ty := mkApp3 (mkConst `Acc [u]) α r x
    return some (mkApp3 q ty e (mkApp (accessible u α r h) x))
  let value := Expr.lam `q pickTy (body.abstract #[q]) .default
  let type := Expr.forallE `q pickTy d.type .default
  let tgt := `Lifted.WellFounded.fix
  push (.defnDecl {name:=tgt, levelParams:=d.levelParams, type, value, hints:=d.hints, safety:=.safe})
  let left := mkApp (mkConst tgt [u,v]) (mkBVar 0)
  let right := mkConst `WellFounded.fix [u,v]
  let .ok (.sort w) := Kernel.check (← get).env {} d.type | throw <| IO.userError "fix type"
  push (.thmDecl {
    name:=`Lifted.fix_eq, levelParams:=d.levelParams,
    type:=.forallE `q pickTy (mkApp3 (mkConst `Eq [w]) d.type left right) .default,
    value:=.lam `q pickTy (mkApp2 (mkConst `Eq.refl [w]) d.type right) .default})
  modify fun s => {s with done := s.done.insert `WellFounded.fix tgt}
  IO.println "Verified the universal equality with WellFounded.fix."

/-- Copy only definitions that depend on the recursion operator. Each
copy takes the same proof-valued selector. Preserve the kernel's
primitive arithmetic operations. -/
partial def visit (n : Name) : M Name := do
  if let some m := (← get).done.find? n then return m
  modify fun s => {s with done := s.done.insert n n}
  if [`Nat.add,`Nat.sub,`Nat.mul,`Nat.div,`Nat.mod,`Nat.gcd,`Nat.pow,`Nat.beq,`Nat.ble,
      `Nat.land,`Nat.lor,`Nat.xor,`Nat.shiftLeft,`Nat.shiftRight].contains n then return n
  let some (.defnInfo info) := (← get).env.toKernelEnv.find? n | return n
  let mut changed := false
  for dep in info.value.getUsedConstants do
    if (← visit dep) != dep then changed := true
  if !changed then return n
  let sub := (← get).done
  let q := mkFVar ⟨`certParam⟩
  let body := info.value.replace fun
    | .const c ls =>
      let m := (sub.find? c).getD c
      if c == m then none else some (mkApp (mkConst m ls) q)
    | _ => none
  let value := Expr.lam `q pickTy (body.abstract #[q]) .default
  let type := Expr.forallE `q pickTy info.type .default
  let tgt := `Lifted ++ n
  push (.defnDecl {name:=tgt, levelParams:=info.levelParams, type, value, hints:=info.hints, safety:=.safe})
  modify fun s => {s with done := s.done.insert n tgt}
  return tgt

/-- Reprove the equality for the original test. Both projections are
proofs of the same proposition, so reflexivity proves their equality. -/
def target (n : Name) : Name := `WFProof ++ n

def prove (n : Name) : M Unit := do
  let m ← visit n
  if m == n then throw <| IO.userError s!"No recursion was replaced in {n}"
  let tmp := `WFReduction ++ n
  let full := mkApp (mkConst m) (pick 0)
  let old := mkApp (mkConst m) (pick 1)
  let B := mkConst `Bool
  let T := mkConst `Bool.true
  let yes := fun e => mkApp3 (mkConst `Eq [.succ .zero]) B e T
  push (.thmDecl {
    name:=tmp, levelParams:=[], type:=yes full,
    value:=mkApp2 (mkConst `Eq.refl [.succ .zero]) B T})
  let heq := mkApp2 (mkConst `Eq.refl [.zero]) pickTy (pick 1)
  let eq := mkApp6 (mkConst `congrArg [.zero,.succ .zero]) pickTy B
    (pick 1) (pick 0) (mkConst m) heq
  let proof := mkApp6 (mkConst `Eq.trans [.succ .zero]) B old full T eq (mkConst tmp)
  push (.thmDecl {name:=target n, levelParams:=[], type:=yes (mkConst n), value:=proof})

def run (env : Environment) (tests : List Name) : IO State := do
  unless tests.length == extra.length && tests.eraseDups.length == extra.length &&
      tests.all (fun n => extra.contains (Isolate.releaseName n)) do
    throw <| IO.userError "Unexpected set of tests with well-founded recursion"
  let (_,s) ← (init *> tests.forM prove).run {env}
  for n in tests do
    let (_,deps) := ((ReplayDependencies.collect (target n)).run s.env).run {}
    for a in deps.axioms do
      unless [`propext,`Classical.choice,`Quot.sound].contains a do
        throw <| IO.userError s!"Unexpected axiom {a} in the proof for {n}"
    IO.println s!"Proved by conversion and proof irrelevance: {n}"
  return s

end WFConversion

def selected : List String := [
  "SPA.Global.Reference.order_range._nativeDecide_1_1",
  "SPA.Global.orbit_tail_budget._nativeDecide_1_1",
  "SPA.Global.input_mass._nativeDecide_1_4",
  "SPA.Global.orbit_trace._nativeDecide_1_6",
  "SPA.Global.orbit_trace._nativeDecide_1_8",
  "SPA.Global.orbit_trace._nativeDecide_1_4",
  "SPA.Global.small_orbits_of_image._nativeDecide_1_1",
  "SPA.Global.start_contains._nativeDecide_1_1",
  "_private.SPAnalysis.ResidualScalars.0.SPA.MomentQuadrature.five_head_tail_check._nativeDecide_1_1",
  "_private.ThreeSat.Stability.Prices.0.ThreeSat.Stability.icheck._nativeDecide_1_1",
  "ThreeSat.Stability.priceI_tail._nativeDecide_1_1",
  "_private.ThreeSat.Stability.Prices.0.ThreeSat.Stability.jzero._nativeDecide_1_1",
  "_private.ThreeSat.Stability.Prices.0.ThreeSat.Stability.jone._nativeDecide_1_1",
  "_private.ThreeSat.Stability.Prices.0.ThreeSat.Stability.jcheck._nativeDecide_1_1",
  "ThreeSat.Coordinate.inv_cap._nativeDecide_1_3",
  "ThreeSat.Stencil.common_pos._nativeDecide_1_1",
  "ThreeSat.Packet.form_left._nativeDecide_1_1",
  "ThreeSat.Packet.snug_left._nativeDecide_1_1",
  "ThreeSat.Packet.form_right._nativeDecide_1_1",
  "ThreeSat.Midpoint.capQ_bound._nativeDecide_1_1",
  "ThreeSat.Curvature.tail_ok._nativeDecide_1_1",
  "ThreeSat.Curvature.ratio_ok._nativeDecide_1_1",
  "ThreeSat.Prior.first_zero._nativeDecide_1_1",
  "ThreeSat.Radar.alpha_sum._nativeDecide_1_1",
  "_private.SurveyLink.Trial.0.ThreeSat.Link.valid._nativeDecide_1_1",
  "ThreeSat.Link.atom_total._nativeDecide_1_1",
  "ThreeSat.Link.atom_sites._nativeDecide_1_1",
  "ThreeSat.Reference.checked_sites._nativeDecide_1_1",
  "ThreeSat.Reference.checked_marks._nativeDecide_1_1",
  "ThreeSat.Phase.atoms_ok._nativeDecide_1_1",
  "ThreeSat.Reference.coarse_good._nativeDecide_1_1",
  "ThreeSat.Reference.coarse_mass._nativeDecide_1_1",
  "ThreeSat.Reference.gap_mass._nativeDecide_1_1",
  "ThreeSat.Reference.out_valid._nativeDecide_1_1",
  "ThreeSat.Reference.fine_good._nativeDecide_1_1",
  "ThreeSat.Reference.fine_mass._nativeDecide_1_1",
  "ThreeSat.Curvature.length_ok._nativeDecide_1_1",
  "ThreeSat.Curvature.nodup._nativeDecide_1_1",
  "ThreeSat.Curvature.edge_ok._nativeDecide_1_1",
  "ThreeSat.Curvature.cost_ok._nativeDecide_1_1",
  "ThreeSat.Curvature.witnessed._nativeDecide_1_1"]
partial def bits (b : Expr) : IO (List Name) := do
  if b.isAppOfArity `Bool.and 2 then
    return (← bits b.appFn!.appArg!) ++ (← bits b.appArg!)
  let .const n [] := b | throw <| IO.userError "Expected a closed Boolean test"
  return [n]

def yes (t : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) t (mkConst `Bool.true)

def reflTrue := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.true)

def combination (x y : Expr) := mkApp2 (mkConst `Bool.and) x y

partial def group (xs : Array Name) : Expr :=
  if xs.size ≤ 1 then mkConst xs[0]!
  else
    let m := xs.size/2
    combination (group (xs.extract 0 m)) (group (xs.extract m xs.size))

partial def separate (bits h : Expr) (dict : NameMap Expr) : IO (NameMap Expr) := do
  if bits.isAppOfArity `Bool.and 2 then
    let x := bits.appFn!.appArg!
    let y := bits.appArg!
    let hp := mkApp4 (mkConst `Iff.mp) (yes bits) (mkAnd (yes x) (yes y))
      (mkApp2 (mkConst `Bool.and_eq_true_iff) x y) h
    let a := mkApp3 (mkConst `And.left) (yes x) (yes y) hp
    let b := mkApp3 (mkConst `And.right) (yes x) (yes y) hp
    return ← separate y b (← separate x a dict)
  let .const n [] := bits | throw <| IO.userError "Malformed leaf"
  if dict.contains n then throw <| IO.userError s!"Duplicate leaf {n}"
  return dict.insert n h

partial def combine (e : Expr) (dict : NameMap Expr) : IO Expr := do
  if e.isAppOfArity `Bool.and 2 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    let hp := mkApp4 (mkConst `And.intro) (yes x) (yes y)
      (← combine x dict) (← combine y dict)
    return mkApp4 (mkConst `Iff.mpr) (yes e) (mkAnd (yes x) (yes y))
      (mkApp2 (mkConst `Bool.and_eq_true_iff) x y) hp
  let .const n [] := e | throw <| IO.userError "Malformed leaf"
  let some proof := dict.find? n | throw <| IO.userError s!"No proof for {n}"
  return proof

def validate (env : Environment) (n : Name) : IO Unit := do
  let (_, report) := ((ReplayDependencies.collect n).run env).run {}
  IO.println s!"Direct proof {n} depends on {report.axioms}"
  for a in report.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  for a in [`Lean.reduceBool,`Lean.ofReduceBool,`Lean.trustCompiler,`sorryAx] do
    if report.visited.contains a then throw <| IO.userError s!"Forbidden dependency {a}"

/-- Reuse the closed proof only for a test in the remaining group. -/
def nativeProofs (rest : List Name) : CoreM (NameMap Expr) := do
  let report ← Isolate.inventory #[`Random3SAT.paper]
  let mut dict : NameMap Expr := {}
  for n in report.tests do
    let .thmInfo info ← getConstInfo n | throwError "Expected theorem {n}"
    let v := info.value
    unless v.isAppOfArity `of_decide_eq_true 3 && v.appArg!.isAppOfArity `CertifiedDecision.record 3 do
      throwError "Unexpected native proof {n}"
    let test := v.appArg!.getAppArgs[0]!
    let .const t [] := test | throwError "Not a closed test in {n}"
    if !rest.contains t then continue
    let e := mkApp2 (mkConst `decide_eq_true_iff) info.type v.getAppArgs[1]!
    let pr := mkApp4 (mkConst `Iff.mpr) (yes test) info.type e (mkConst n)
    dict := dict.insert t pr
  return dict

def emit : CoreM Unit := do
  let env ← getEnv
  let some (.defnInfo d) := env.toKernelEnv.find? `Random3SAT.checker
    | throwError "No checker in Reduction"
  let all ← bits d.value
  unless all.length == 129 && all.eraseDups.length == 129 do
    throwError "Expected exactly 129 distinct tests"
  let (extra,other) := all.partition (fun n => WFConversion.extra.contains (Isolate.releaseName n))
  let (small,rest) := other.partition (fun n => selected.contains (Isolate.releaseName n))
  unless small.length == selected.length && !rest.isEmpty &&
      selected.all (fun s => small.any (fun n => Isolate.releaseName n == s)) do
    throwError "Unexpected tests in the direct group"
  let prepared ← WFConversion.run env extra
  for decl in prepared.generated do
    addDecl decl
  let mut proofs : NameMap Expr := {}
  for n in extra do
    proofs := proofs.insert n (mkConst (WFConversion.target n))
  for n in small, i in [1:small.length+1] do
    let leaf := Name.num `Conversion.proven i
    IO.println s!"Proving by reduction {i} {n}"
    (← IO.getStdout).flush
    addDecl (.thmDecl {
      name:=leaf, levelParams:=[], type:=yes (mkConst n), value:=reflTrue})
    proofs := proofs.insert n (mkConst leaf)
  let restBits := group rest.toArray
  let code := `Random3SAT.remaining
  addDecl (.defnDecl {
    name:=code,levelParams:=[],type:=mkConst `Bool,
    value:=restBits,hints:=.regular 0,safety:=.safe})
  let needed := yes (mkConst code)
  let h := mkBVar 0
  let value ← combine d.value (← separate restBits h proofs)
  let key := `Random3SAT.recover
  addDecl (.thmDecl {
    name:=key,levelParams:=[],
    type:=.forallE `h needed (yes (mkConst d.name)) .default,
    value:=.lam `h needed value .default})
  validate (← getEnv) key
  let proved ← combine restBits (← nativeProofs rest)
  addDecl (.thmDecl {
    name:=`Random3SAT.remaining_passes,levelParams:=[],type:=needed,value:=proved})
  IO.println s!"The kernel proved {small.length + extra.length} tests, leaving {rest.length}."

end Conversion

run_cmd Lean.Elab.Command.liftCoreM Conversion.emit

namespace Random3SAT

theorem of_remaining (h : remaining = true) : Claim :=
  of_check (recover h)

theorem paper_of_remaining (h : remaining = true) : Paper :=
  paper_of_check (recover h)

theorem main_reduced : Claim := of_remaining remaining_passes

theorem paper_reduced : Paper := paper_of_remaining remaining_passes

theorem exponential_of_remaining (h : remaining = true) (r : ℝ) (hr : Prediction r) :
    ExponentialTransition r := exponential_of_check (recover h) r hr

theorem exponential_reduced (r : ℝ) (hr : Prediction r) : ExponentialTransition r :=
  exponential_of_remaining remaining_passes r hr

end Random3SAT
