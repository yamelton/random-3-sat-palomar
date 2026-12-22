module
public import BypassLow.Fast.Reduce
import all BypassLow.Fast.Reduce
public meta import BypassLow.Fast.Reduce
public import BypassLow.Fast.Inputs
import all BypassLow.Fast.Inputs
public meta import BypassLow.Fast.Inputs
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace BypassFast
run_cmd Lean.Elab.Command.liftCoreM <| BypassLow.Reduction.assemble route available expected

theorem conditional (h : pending = true) (cert : Evidence) :
    Random3SAT.Published.Theorem_1_1 ∧ Random3SAT.Published.Proposition_7_4 :=
  Published.of_remaining (recover h) cert

#print axioms conditional
end BypassFast
