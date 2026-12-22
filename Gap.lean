module
public import SurveyLink
import all SurveyLink
public import Gap.Literal
import all Gap.Literal
@[expose] public section


/-! The quantitative information gap and the two equality cases
for the selected law. -/
namespace ThreeSat.Gap

theorem interior : Interior := by
  intro E hp hc hlo hhi
  have hw := Link.context hp hc
  apply Window.coverage hw
  refine ⟨?_, hw.data.upper hhi⟩
  rw [Limit.atH_eq, Int.cast_ofNat]
  linarith only [hlo]

end ThreeSat.Gap

namespace ThreeSat.Link

theorem information_gap {E : Info.Experiment} (hp : E.prior = process.data.ν)
    (h : E.Martingale) :
    E.value process.rate rSP ≤ -(8/10^6)*(min E.explained E.hidden)^2 :=
  Gap.value Gap.interior hp (E.martingale_calibrated h)

end ThreeSat.Link

namespace Random3SAT

theorem information_gap : InformationGap := gap_of_interior ThreeSat.Gap.interior

theorem complete : Claim ∧ InformationGap ∧ Characterization :=
  ⟨main, information_gap, characterization⟩

end Random3SAT
