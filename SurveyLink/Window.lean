module
public import SurveyLink.Middle
import all SurveyLink.Middle
public import ThreeSat.Limit.Full
import all ThreeSat.Limit.Full
public import ThreeSat.Tint.Paid
import all ThreeSat.Tint.Paid
@[expose] public section

open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


open SPA.Global

theorem upper_moment (i : ℕ) (hi : 0 < i) : moment survey i ≤ 2/i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hm : survey ∈ smallClass 3 idx := by rw [carrier_eq]; exact survey_mem
  have he := panel_moment_bound (Or.inl rfl) idx hm j
  rw [Nat.cast_succ]
  exact he.trans ((le_div_iff₀ (by positivity)).mpr (upper_cap j))

theorem square_distance (i : ℕ) :
    |moment survey i^2-moment ξ i^2| ≤ 3/10^11 := by
  have hu := near_warning (i+1)
  rw [Finset.sum_range_succ] at hu
  have hw := (le_add_of_nonneg_left (Finset.sum_nonneg (s:=Finset.range i)
    (fun j _ => sq_nonneg _))).trans hu
  change (moment trueWarning i - moment warning i)^2 ≤ _ at hw
  rw [trueWarning,warning,productLaw_moment,productLaw_moment] at hw
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

theorem prior_input {E : Info.Experiment} (hp : E.prior = process.data.ν) :
    Prior.Input E (singles atoms) := by
  constructor
  · intro i hi
    rw [Info.Experiment.b,hp]
    exact upper_moment i hi
  intro i
  have hw := square_distance i
  rw [atom_moments,Propagation.average,atom_total] at hw
  rw [Info.Experiment.b,hp]
  exact hw

theorem window {E : Info.Experiment} (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    Limit.Data E process Prior.initial :=
  ⟨h,hp,prior_enclosure hp,phase_input hp,Prior.have_correct (prior_input hp),Prior.ok⟩

theorem anchor_table {E : Info.Experiment} (hp : E.prior = process.data.ν) :
    Tint.Accurate E.warning process.rate (Tint.levels Tint.shade) :=
  Tint.accurate Tint.paid_shade (phase_input hp)

end ThreeSat.Link
