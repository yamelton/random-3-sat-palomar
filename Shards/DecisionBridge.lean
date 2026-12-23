module
public import Reduction
import all Reduction
import Lean
@[expose] public section

/- Match the expanded decision expression before importing the large certificate data.
The kernel checks both sides by conversion and the witness is the identity. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM do
  let .defnInfo d ← getConstInfo `Random3SAT.checker | throwError "missing"
  let rec names (e : Expr) : List Name :=
    match e with
    | .app (.app _ a) b => names a ++ names b
    | _ => [e.constName!]
  let yes := fun (t : Expr) => mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) t (mkConst `Bool.true)
  for n in names d.value, i in [1:130] do
    let .defnInfo v ← getConstInfo n | throwError "Missing test {n}"
    let t := yes v.value
    addDecl (.thmDecl {
      name:=Name.num `K3Shards.TestBridge i, levelParams:=[],
      type:=.forallE `h t (yes (mkConst n)) .default,
      value:=.lam `h t (mkBVar 0) .default})
