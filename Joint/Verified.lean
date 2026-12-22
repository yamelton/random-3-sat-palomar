module
public import Joint.Coordinates
import all Joint.Coordinates
public import KernelReduction
import all KernelReduction
@[expose] public section


/-! The proof conditional on the original list of 79 tests.
Joint.Replay recovers this hypothesis from separately checked
certificates and exposes the two theorems in the paper's coordinates. -/
namespace Random3SAT.Joint

theorem of_remaining (h : remaining = true) : Theorem_1_1 ∧ Proposition_7_4 :=
  of_paper (paper_of_remaining h)

#print axioms of_paper
#print axioms critical
#print axioms of_remaining

end Random3SAT.Joint

