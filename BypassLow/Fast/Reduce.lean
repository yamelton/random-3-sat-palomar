module
public import BypassLow.Fast.Paper
import all BypassLow.Fast.Paper
public meta import BypassLow.Fast.Paper
public import BypassLow.Fast.Rules
import all TrackKThree.Uniform
public import KernelReduction
import all BypassLow.Decisions
import all Reduction
import all Joint.Coordinates
import all BypassLow.Substitution
public meta import BypassLow.Fast.Rules
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace BypassFast

run_cmd Lean.Elab.Command.liftCoreM <| BypassLow.Reduction.emit route rules

theorem Joint.of_remaining (h : remaining = true) (cert : Evidence) :
    Random3SAT.Joint.Theorem_1_1 ∧ Random3SAT.Joint.Proposition_7_4 :=
  Random3SAT.Joint.of_paper (paper_of_remaining h cert)

theorem Published.of_remaining (h : remaining = true) (cert : Evidence) :
    Random3SAT.Published.Theorem_1_1 ∧ Random3SAT.Published.Proposition_7_4 :=
  Random3SAT.Published.of_joint (Joint.of_remaining h cert)

#print axioms Checked.BypassFinite.low021
#print axioms Checked.Bypass21.high_of
#print axioms Checked.TrackStair.Ready.proved
#print axioms Joint.of_remaining
#print axioms Published.of_remaining
end BypassFast
