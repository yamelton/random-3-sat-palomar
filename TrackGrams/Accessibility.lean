module
public import Lean
@[expose] public section


/- Restricted to the small prerequisites of the matrix check.
   Recursion rewriting adapted from Conversion.WFConversion in KernelReduction. -/
namespace TrackGrams.Accessibility
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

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
  let tgt := `TrackGrams.Accessible.WellFounded.fix
  push (.defnDecl {name:=tgt, levelParams:=d.levelParams, type, value, hints:=d.hints, safety:=.safe})
  let left := mkApp (mkConst tgt [u,v]) (mkBVar 0)
  let right := mkConst `WellFounded.fix [u,v]
  let .ok (.sort w) := Kernel.check (← get).env {} d.type | throw <| IO.userError "fix type"
  push (.thmDecl {
    name:=`TrackGrams.Accessible.fix_eq, levelParams:=d.levelParams,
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
  let tgt := `TrackGrams.Accessible ++ n
  push (.defnDecl {name:=tgt, levelParams:=info.levelParams, type, value, hints:=info.hints, safety:=.safe})
  modify fun s => {s with done := s.done.insert n tgt}
  return tgt


def yes (t : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) t (mkConst `Bool.true)

def reflTrue := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.true)

def install (tests : List Name) : CoreM Unit := do
  let env ← getEnv
  let (_,s) ← (init *> tests.forM (fun n => do
    let m ← visit n
    if m == n then
      -- A test without WellFounded.fix can use ordinary kernel conversion.
      push (.defnDecl {name:=`TrackGrams.Accessible ++ n, levelParams:=[], type:=.forallE `q pickTy (mkConst `Bool) .default, value:=.lam `q pickTy (mkConst n) .default, hints:=.regular 1, safety:=.safe}))).run {env}
  for d in s.generated do addDecl d

def prove (n goal : Name) : CoreM Unit := do
  let m := `TrackGrams.Accessible ++ n
  let t ← IO.monoMsNow
  IO.println s!"Starting {n}"
  (← IO.getStdout).flush
  let tmp := goal ++ `reduced
  let full := mkApp (mkConst m) (pick 0)
  let old := mkApp (mkConst m) (pick 1)
  let B := mkConst `Bool
  let T := mkConst `Bool.true
  addDecl (.thmDecl {name:=tmp, levelParams:=[], type:=yes full, value:=reflTrue})
  let heq := mkApp2 (mkConst `Eq.refl [.zero]) pickTy (pick 1)
  let eq := mkApp6 (mkConst `congrArg [.zero,.succ .zero]) pickTy B
    (pick 1) (pick 0) (mkConst m) heq
  let proof := mkApp6 (mkConst `Eq.trans [.succ .zero]) B old full T eq (mkConst tmp)
  addDecl (.thmDecl {name:=goal, levelParams:=[], type:=yes (mkConst n), value:=proof})
  IO.println s!"Scalar {n} proved in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush
end TrackGrams.Accessibility
