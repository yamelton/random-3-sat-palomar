module
public import TrackKThree.Interval
import all TrackKThree.Interval
public import BypassLow.Fast.Assembly
import all BypassLow.Fast.Assembly
public import BypassLow.Fast.Verified
import all BypassLow.Fast.Verified
@[expose] public section


namespace BypassFast
theorem paper_of_pending (h : pending = true) : Random3SAT.Paper :=
  paper_of_remaining (recover h) ready

theorem Joint.of_pending (h : pending = true) :
    Random3SAT.Joint.Theorem_1_1 ∧ Random3SAT.Joint.Proposition_7_4 :=
  Joint.of_remaining (recover h) ready

theorem Published.of_pending (h : pending = true) :
    Random3SAT.Published.Theorem_1_1 ∧ Random3SAT.Published.Proposition_7_4 :=
  conditional h ready

#print axioms paper_of_pending
#print axioms Joint.of_pending
#print axioms Published.of_pending
end BypassFast

namespace Random3SAT.Verified

theorem theorem_1_1 : Random3SAT.Published.Theorem_1_1 :=
  (BypassFast.Published.of_pending BypassFast.pending_passes).1

theorem proposition_7_4 : Random3SAT.Published.Proposition_7_4 :=
  (BypassFast.Published.of_pending BypassFast.pending_passes).2

theorem threshold_interval :
    Random3SAT.Published.alpha ∈
      Set.Icc (4.26678429402444381060675 : ℝ) 4.26678429402444381061325 :=
  TrackKThree.interval_of_paper (BypassFast.paper_of_pending BypassFast.pending_passes)

#print axioms theorem_1_1
#print axioms proposition_7_4
#print axioms threshold_interval
end Random3SAT.Verified
