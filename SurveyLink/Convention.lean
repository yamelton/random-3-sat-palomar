module
public import Criterion.Logarithms
import all Criterion.Logarithms
public import Criterion.Variational
import all Criterion.Variational
@[expose] public section


open MeasureTheory SurveyPropagation
noncomputable section

namespace Random3SAT

/-- The selected-score convention in the auxiliary library is the
negative of the expected log-score convention in the statement. -/
theorem av_score_eq {r : ℝ} (hr : 0 ≤ r) (μ : Survey) :
    score 3 (by decide) r.toNNReal μ = -trialScore r μ := by
  have hc : ThreeSat.Link.clauseCost μ = clauseCost μ := by
    have hm : Measurable logCost := by unfold logCost; fun_prop
    rw [ThreeSat.Link.clauseCost, productLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_leafProduct _).aemeasurable hm.aestronglyMeasurable,
      clauseCost, ← integral_neg]
    rfl
  have hs : ThreeSat.Link.rootCost r.toNNReal μ = siteCost r μ := by
    rw [siteCost,sides_eq hr,← integral_neg]
    rfl
  rw [ThreeSat.Link.score_eq, Real.coe_toNNReal _ hr,hc,hs,trialScore]
  ring

end Random3SAT
