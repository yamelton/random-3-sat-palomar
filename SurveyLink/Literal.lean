module
public import Criterion.Logarithms
import all Criterion.Logarithms
public import SurveyLink.Statement
import all SurveyLink.Statement
@[expose] public section


open Filter MeasureTheory Set SurveyPropagation
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

theorem finite_at_limit {r : ℝ} (hr : r ∈ Icc (420/100 : ℝ) (428/100)) {μ : Survey}
    (h : Tendsto (ordinary 3 (by decide) r.toNNReal) atTop (𝓝 μ)) : finiteInverse μ := by
  obtain ⟨h₁,_,h₂,_⟩ := ThreeSat.Link.selection r hr
  rwa [← tendsto_nhds_unique h₁ h]

theorem prediction_iff (r : ℝ) : Prediction r ↔ ThreeSat.SurveyPrediction r := by
  constructor
  · rintro ⟨hr,μ,ν,hit,ht,hz⟩
    have hr' : 0 ≤ r := le_trans (by norm_num) hr.1
    rw [(iterates_iff hr' μ).mp hit] at ht
    exact ⟨hr,ν,ht,(zero_iff hr' _ (finite_at_limit hr ht)).mp hz⟩
  rintro ⟨hr,ν,ht,hz⟩
  have hr' : 0 ≤ r := le_trans (by norm_num) hr.1
  exact ⟨hr,_,ν,(iterates_iff hr' _).mpr rfl,ht,(zero_iff hr' _ (finite_at_limit hr ht)).mpr hz⟩

theorem claim_of_threshold (h : ThreeSat.IsThreshold ThreeSat.Link.rSP) : Claim := by
  have he (r : ℝ) : Prediction r ↔ r = ThreeSat.Link.rSP :=
    (prediction_iff _).trans (ThreeSat.Link.prediction_iff _)
  refine ⟨⟨_,(he _).mpr rfl,fun r h => (he r).mp h⟩,fun r => ?_,fun r ht => ?_⟩
  · rw [prediction_iff,threshold_iff]
    exact ThreeSat.Link.from_threshold h r
  · rw [((threshold_iff r).mp ht).unique h]
    exact ThreeSat.Link.sharp

end Random3SAT
