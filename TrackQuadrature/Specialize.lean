module
public import TrackQuadrature.CircuitExtra
import all TrackQuadrature.CircuitExtra
public import TrackQuadrature.Fold
import all TrackQuadrature.Fold
@[expose] public section


/-! Propagate the definitionally equal arithmetic kernels through the
surrounding loops. Each replacement uses congrArg on already proved equal functions. -/
namespace TrackQuadrature.Kernel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

abbrev Redirect := NameMap Name

private def swapNames (m : Redirect) (e : Expr) := e.replace fun
  | .const n u => match m.find? n with
    | some target => if target == n then none else some (mkConst target u)
    | none => none
  | _ => none

private def redirectProof (m : Redirect) (d : DefinitionVal) : CoreM Expr := do
  let mut lhs := d.value
  let mut pr := refl d.type d.value
  for x in d.value.getUsedConstants do
    let some y := m.find? x | continue
    if y == x then continue
    let xt := (←getConstInfo x).type
    let v := mkFVar (←mkFreshFVarId)
    let replaced := lhs.replace fun e => if e.isConstOf x then some v else none
    let abstraction := replaced.abstract #[v]
    let fn := mkLambda `u .default xt abstraction
    let rhs := abstraction.instantiate1 (mkConst y)
    let h := mkApp6 (mkConst ``congrArg [univ,univ]) xt d.type (mkConst x) (mkConst y)
      fn (mkConst (y ++ `ok))
    pr := mkApp6 (mkConst ``Eq.trans [univ]) d.type d.value lhs rhs pr h
    lhs := rhs
  return pr

partial def visit (n : Name) : StateT Redirect CoreM Unit := do
  if !(Name.isPrefixOf `TrackQuadrature n) then return
  if (←get).contains n then return
  modify (·.insert n n)
  let .defnInfo d ← getConstInfo n | return
  for c in d.value.getUsedConstants do visit c
  let body := swapNames (←get) d.value
  if body == d.value then return
  unless d.levelParams.isEmpty do throwError "unexpected universe parameter in {n}"
  let target := n.replacePrefix `TrackQuadrature `TrackQuadrature.Fast
  putDef target d.type body
  let pr ← redirectProof (←get) d
  prove (target ++ `ok) (eqT d.type (mkConst n) (mkConst target)) pr
  modify (·.insert n target)

def redirects : Redirect :=
  let m : Redirect := {}
  let m := m.insert ``phaseDouble `TrackQuadrature.Fast.double
  let m := m.insert ``phaseOdd `TrackQuadrature.Fast.odd
  let m := m.insert ``B.expSum `TrackQuadrature.Fast.series
  let m := m.insert ``A.mass `TrackQuadrature.Fast.mass
  let m := m.insert ``B.odds `TrackQuadrature.Fast.odds
  let m := m.insert ``trig `TrackQuadrature.Fast.trig
  m

def specialize : CoreM Unit := do
  let _ ← (do visit ``columnsFor; visit ``runAt; visit ``makeHeader; visit ``ready).run redirects

end TrackQuadrature.Kernel
