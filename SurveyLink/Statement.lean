module
public import SurveyLink.Closing
import all SurveyLink.Closing
public import ThreeSat.SetModel
import all ThreeSat.SetModel
@[expose] public section


/-! A statement in terms of the iteration from the point mass at one half.
Only the iteration at the proposed density enters this definition. -/
open Filter Set SurveyPropagation OAI.FixedClauseThreshold
open scoped Topology

namespace ThreeSat

def SurveyPrediction (r : ℝ) : Prop :=
  r ∈ Icc (420/100 : ℝ) (428/100) ∧
  ∃ μ : Law, Tendsto (ordinary 3 (by decide) r.toNNReal) atTop (𝓝 μ) ∧
    score 3 (by decide) r.toNNReal μ = 0

namespace Link

theorem prediction_iff (r : ℝ) : SurveyPrediction r ↔ r = rSP := by
  constructor
  · rintro ⟨hr, μ, hμ, hzero⟩
    have hd : r ∈ domain 3 := hr
    have he := tendsto_nhds_unique (selection r hd).1 hμ
    apply (selected_iff r).mp
    exact ⟨hd, family, selection, by rw [selectedScore, he]; exact hzero⟩
  rintro rfl
  exact ⟨selected.1, survey, (selection _ selected.1).1, score_zero⟩

theorem prediction : SurveyPrediction rSP := (prediction_iff _).mpr rfl

theorem unique_prediction : ∃! r : ℝ, SurveyPrediction r :=
  ⟨rSP,prediction,fun r h => (prediction_iff r).mp h⟩

theorem from_threshold (ht : IsThreshold rSP) (r : ℝ) :
    SurveyPrediction r ↔ IsThreshold r := by
  rw [prediction_iff]
  exact ⟨fun h => h.symm ▸ ht,fun h => h.unique ht⟩

theorem center_from_threshold (ht : IsThreshold rSP) :
    limitingCenter 3 = rSP := limit_isThreshold.unique ht

end Link

end ThreeSat
