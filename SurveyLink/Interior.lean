module
public import SurveyLink.Fixed
import all SurveyLink.Fixed
public import ThreeSat.Blind.Exclude
import all ThreeSat.Blind.Exclude
@[expose] public section


/-! Any violation of the desired comparison has an interior maximizer.
The uninformative and the fully revealing cases are both excluded. -/

open OAI.FixedClauseThreshold ThreeSat.Stability ThreeSat.Info

namespace ThreeSat.Link

theorem near_uninformative :
    ∃ δ > 0, ∀ (E : Experiment) (he : E.prior = process.data.ν) (h : E.Calibrated),
      (Extremum.next h he).c = E.c → E.explained ≤ δ → E.Blind :=
  Blind.exclude process upper_rate

def Interior (δ : ℝ) : Prop :=
  ∀ (E : Experiment) (he : E.prior = process.data.ν) (h : E.Calibrated),
    Extremum.Maximum process rSP E → (Extremum.next h he).c = E.c →
    1/10^8 < E.hidden → δ < E.explained → E.difference process.rate rSP ≤ 0

theorem threshold_of_interior :
    ∃ δ > 0, Interior δ → limitingCenter 3 = rSP ∧ IsThreshold rSP := by
  obtain ⟨δ,hδ,hw⟩ := Blind.witnesses rate_eq
    (lt_trans (by norm_num) rate_bounds.1) upper_rate balanced
  refine ⟨δ,hδ,fun h => threshold_of_comparison ?_⟩
  by_contra hn
  obtain ⟨E,he,hc,hm,hf,ha,hb,hv⟩ := hw hn
  exact hv.not_ge (h E he hc hm hf ha hb)

end ThreeSat.Link
