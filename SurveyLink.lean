module
public import Criterion
import all Criterion
public import Criterion.Upper
import all Criterion.Upper
public import SurveyLink.Threshold
import all SurveyLink.Threshold
public import SurveyLink.Literal
import all SurveyLink.Literal
public import SurveyLink.Convention
import all SurveyLink.Convention
@[expose] public section


/-!
See ThreeSat/Problem.lean for the definition of the claim using only
mathlib. ThreeSat.Link.threshold gives the corresponding result in the
notation of the published Lean libraries.
-/

namespace Random3SAT

open ThreeSat.Link

theorem selected_hypotheses : Hypotheses rSP survey := by
  refine ⟨selected.1,?_,cap.1,cap.2,(zero_iff positive.le _ cap.1).mpr score_zero,?_,?_⟩
  · rw [update_eq positive.le,fixed]
  · have hr : Direct.rate rSP = rate :=
      NNReal.eq (by rw [Direct.rate_eq positive.le,rate_eq])
    have hm : data.μ = Direct.signs survey (Direct.rate rSP) := by
      rw [hr, Direct.signs, Direct.warnings, pair_eq]
      rfl
    apply (Direct.stability_iff (A:=data) positive.le rfl hm).mpr
    rw [hr]
    exact stability
  · exact (Direct.information_iff (P:=process) rfl rate_eq).mpr
      (comparison.information balanced)

theorem characterization_of (hc : Criterion) :
    ∀ r : ℝ, (∃ ν : Survey, Hypotheses r ν) ↔ Threshold r := by
  intro r
  refine ⟨fun ⟨ν,h⟩ => hc r ν h,fun ht => ?_⟩
  have ha := hc rSP survey selected_hypotheses
  have he := ((threshold_iff _).mp ht).unique ((threshold_iff _).mp ha)
  exact he.symm ▸ ⟨survey,selected_hypotheses⟩

theorem claim_of_criterion (hc : Criterion) : Claim :=
  claim_of_threshold ((threshold_iff _).mp (hc rSP survey selected_hypotheses))

theorem characterization : Characterization := characterization_of criterion

theorem main : Claim := claim_of_criterion criterion

theorem lower_bound (r : ℝ) (hr : Prediction r) (c : ℝ) (hc : 0 ≤ c) (h : c < r) :
    Filter.Tendsto (fun n : ℕ => probability n ⌊c * n⌋₊) Filter.atTop (nhds 1) :=
  ((main.2.1 r).mp hr).2.1 c hc h

theorem upper_bound (r : ℝ) (hr : Prediction r) (c : ℝ) (h : r < c) :
    Filter.Tendsto (fun n : ℕ => probability n ⌊c * n⌋₊) Filter.atTop (nhds 0) :=
  ((main.2.1 r).mp hr).2.2 c h

end Random3SAT
