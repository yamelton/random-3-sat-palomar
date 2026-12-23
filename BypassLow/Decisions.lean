module
public import Reduction
import all Reduction
public import Lean
@[expose] public section

/- Check the individual decision equivalences in the same environment as
the original conjunction, before importing the large certificate tables. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace BypassLow
def decisionName (bit : Name) : Name := `DecisionEquivalence ++ bit

run_cmd Lean.Elab.Command.liftCoreM do
  let .defnInfo d ← getConstInfo `Random3SAT.checker | throwError "Missing checker"
  let rec leaves (e : Expr) : List Name :=
    if e.isAppOfArity `Bool.and 2 then leaves e.appFn!.appArg! ++ leaves e.appArg!
    else [e.constName!]
  for bit in leaves d.value do
    let .defnInfo b ← getConstInfo bit | throwError "Expected decision {bit}"
    unless b.value.isAppOfArity `Decidable.decide 2 do throwError "Not a decision {bit}"
    let p := b.value.appFn!.appArg!
    let test := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) (mkConst bit) (mkConst `Bool.true)
    addDecl (.thmDecl {
      name := decisionName bit, levelParams := [],
      type := mkApp2 (mkConst `Iff) test p,
      value := mkApp2 (mkConst `decide_eq_true_iff) p b.value.appArg! })
end BypassLow
