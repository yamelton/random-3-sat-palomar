module
public import Consequences.Transition
import all Consequences.Transition
public import Gap
import all Gap
@[expose] public section


/-! Additional statements corresponding to the two sampling conventions
and the auxiliary formula in the manuscript. See Manuscript/Statement.lean
for the definitions using mathlib alone. -/

open Filter MeasureTheory Set SurveyPropagation
open scoped Classical Topology
noncomputable section

namespace Random3SAT

theorem selection : Selection := by
  intro r hr
  have hr₀ : 0 ≤ r := le_trans (by norm_num) hr.1
  obtain ⟨hl,hf,hi,hm⟩ := ThreeSat.Link.selection r hr
  refine ⟨ThreeSat.Link.family r,⟨⟨_,(iterates_iff hr₀ _).mpr rfl,hl⟩,?_,hi,?_⟩,?_⟩
  · rw [update_eq hr₀,hf]
  · simpa only [SurveyPropagation.moment, pow_one] using hm
  rintro ν ⟨⟨μ,hμ,hν⟩,_⟩
  rw [(iterates_iff hr₀ μ).mp hμ] at hν
  exact tendsto_nhds_unique hν hl

/-- Exponentially many solutions below the prediction, and exponentially
small satisfiability probability above it, in both sampling models. -/
theorem exponential_at_prediction (r : ℝ) (hr : Prediction r) : ExponentialTransition r :=
  exponential_of_threshold ((main.2.1 r).mp hr)

theorem prediction_iff_exponential (r : ℝ) :
    Prediction r ↔ 0 < r ∧ ExponentialTransition r :=
  (main.2.1 r).trans exponential_iff

theorem global_zeros : GlobalZeros := global_of_claim main selection

theorem trial_zeros (c : ℝ) (hc : Threshold c) : {d | TrialZero d} = Ici c :=
  trial_set_of_claim main selection hc

theorem threshold_variational (r : ℝ) (hr : Threshold r) : Variational r := by
  obtain ⟨ν,hν⟩ := (characterization r).mpr hr
  exact general_variational r ν hν.general

theorem variational (r : ℝ) (hr : Prediction r) : Variational r :=
  threshold_variational r ((main.2.1 r).mp hr)

theorem finite_tests (r : ℝ) (hr : Prediction r) : FiniteTests r :=
  finite_of_variational ((main.2.1 r).mp hr) (variational r hr)

theorem at_prediction (r : ℝ) (hr : Prediction r) : Conclusions r := by
  have ht := (main.2.1 r).mp hr
  refine ⟨lt_of_le_of_lt (main.2.2 r ht) (by norm_num),
    sampling_of_threshold ht, energy_of_threshold ht, variational r hr, finite_tests r hr, ?_⟩
  have he := (ThreeSat.Link.prediction_iff r).mp ((prediction_iff r).mp hr)
  subst r
  intro μ ν hm hv
  rw [(iterates_iff ThreeSat.Link.positive.le μ).mp hm] at hv
  rw [tendsto_nhds_unique hv (ThreeSat.Link.selection _ ThreeSat.Link.selected.1).1]
  exact selected_hypotheses

theorem general_characterization : GeneralCharacterization := by
  intro r
  constructor
  · rintro ⟨ν,h⟩
    exact general_criterion r ν h
  intro h
  obtain ⟨ν, hv⟩ := (characterization r).mpr h
  exact ⟨ν,hv.general⟩

theorem paper : Paper :=
  ⟨main, information_gap, characterization, general_characterization, selection, global_zeros, at_prediction⟩

end Random3SAT
