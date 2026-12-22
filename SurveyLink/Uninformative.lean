module
public import SurveyLink.Diagonal
import all SurveyLink.Diagonal
public import ThreeSat.Batch.Endpoint
import all ThreeSat.Batch.Endpoint
@[expose] public section


/-! Quantitative information comparison next to the diagonal solution. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


theorem correct_rate : Enclosure.Holds Phase.rateBox (2*(process.rate:ℝ)) := by
  change Enclosure.Holds Phase.rateBox (2*(rate:ℝ))
  rw [rate_eq]
  refine Enclosure.Holds.widen (Enclosure.rat _ (by positivity)) (Enclosure.rat _ (by positivity)) ?_ ?_
  · norm_num; linarith only [(abs_le.mp sharp).1]
  · norm_num; linarith only [(abs_le.mp sharp).2]

theorem phase_input {E : Info.Experiment} (hp : E.prior = process.data.ν) :
    Phase.Input E.warning.prior process.rate := by
  rw [Info.Experiment.warning_prior,hp]
  change Phase.Input (((survey : Measure Message).prod (survey : Measure Message)).map Tree.strength) _
  rw [product_two]
  exact ⟨correct_rate,warning,inferInstance,law_realizes,near_warning,
    finiteInverse_productLaw _ _ _ cap.1,finiteInverse_productLaw _ _ _ trial_cap.1⟩

theorem uninformative_region {E : Info.Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) (hs : Curvature.shortfall E.warning ≤ 4/10000) :
    E.difference process.rate rSP ≤ 0 :=
  Batch.comparison h (phase_input hp) hp hs canonical balanced
    (lt_trans (by norm_num) rate_bounds.1) rate_eq upper_rate (diagonal hp h hs)

end ThreeSat.Link

