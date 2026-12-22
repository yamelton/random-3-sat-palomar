module
public import Gap.Conclusion
import all Gap.Conclusion
public import Gap.Statement
import all Gap.Statement
public import SurveyLink.Literal
import all SurveyLink.Literal
@[expose] public section


/-! Identify the laws of the two normalization factors and express
the information inequality directly for a joint probability law. -/
open Filter MeasureTheory Set
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

open ThreeSat ThreeSat.Link ThreeSat.Info

theorem site_failure_eq (E : Experiment) :
    siteFailure rSP E.law = (E.site process.rate).law := by
  have he : (3*rSP/2).toNNReal = process.rate := by
    rw [← rate_eq, Real.toNNReal_coe]
    rfl
  unfold siteFailure
  rw [he]
  rfl

theorem clause_failure_eq (E : Experiment) :
    clauseFailure E.law = E.clause.law := rfl

theorem functional_eq (E : Experiment) :
    functional rSP E.law = E.value process.rate rSP := by
  rw [functional,site_failure_eq,clause_failure_eq]
  rfl

theorem gap_at (mid : Gap.Interior) (E : Experiment) (hp : E.prior = process.data.ν)
    (h : E.Calibrated) : GapAt rSP E.law := by
  have h₁ : explainedVariance E.law = E.explained := (E.explained_mean h).eq
  have h₂ : remainingVariance E.law = E.hidden := (E.hidden_mean h).eq
  rw [GapAt,site_failure_eq,clause_failure_eq,functional_eq,h₁,h₂]
  exact ⟨(E.site process.rate).gain_mean.integrable,E.clause.gain_mean.integrable,
    Gap.value mid hp h, Gap.equality mid hp h⟩

theorem gap_of_interior (mid : Gap.Interior) : InformationGap := by
  intro r hr μ ν hm ht ρ hρ he hc
  have h := (Link.prediction_iff r).mp ((prediction_iff r).mp hr)
  subst r
  rw [(iterates_iff Link.positive.le μ).mp hm] at ht
  have hn : ν = survey := tendsto_nhds_unique ht (selection _ selected.1).1
  subst ν
  have hf : Integrable xGap ρ := by
    have hu : Integrable (fun t : Message => (1-t.val)⁻¹) (ρ.map Prod.fst) := by
      rw [he]
      exact cap.1
    exact hu.comp_measurable measurable_fst
  let E : Experiment := { law := ρ, prob := hρ, finite := hf }
  exact gap_at mid E he (E.martingale_calibrated hc)

end Random3SAT
