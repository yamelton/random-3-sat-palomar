module
public import CertifiedDecision
public import SurveyLink.Polarized
import all SurveyLink.Polarized
public meta import SurveyLink.Polarized
public import SurveyLink.Mesh
import all SurveyLink.Mesh
public meta import SurveyLink.Mesh
public import ThreeSat.Curvature.Columns
import all ThreeSat.Curvature.Columns
public meta import ThreeSat.Curvature.Columns
public import ThreeSat.Curvature.Wave
import all ThreeSat.Curvature.Wave
public meta import ThreeSat.Curvature.Wave
@[expose] public section


/-! The diagonal domination at the selected survey. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


theorem close_moment (i : ℕ) :
    moment survey i ≤ moment ξ i + 1/10^5 := by
  have hh : (moment survey i^2-moment ξ i^2)^2 ≤ (3/10^11:ℝ)^2 := by
    have hu := near_warning (i+1)
    rw [Finset.sum_range_succ] at hu
    have hw := (le_add_of_nonneg_left (Finset.sum_nonneg (s:=Finset.range i)
      (fun j _ => sq_nonneg _))).trans hu
    change (moment trueWarning i - moment warning i)^2 ≤ _ at hw
    rwa [trueWarning,warning,productLaw_moment,productLaw_moment] at hw
  have hk := (abs_le_of_sq_le_sq' hh (by norm_num)).2
  have hx := moment_nonneg ξ i
  nlinarith only [hk,hx]

theorem trial_upper (i : Fin 97) :
    rationalMoment trial i.val + 1/10^5 ≤ (Curvature.B i.val:ℚ)/10^9 := by
  revert i
  record_decision

theorem prior_enclosure {E : Info.Experiment} (hp : E.prior = process.data.ν) :
    Curvature.Prior E := by
  intro i hi
  rw [Info.Experiment.b,hp]
  refine (close_moment i).trans ?_
  rw [ξ,moment_eq,Curvature.up]
  have hw := Rat.cast_le (K:=ℝ) |>.mpr (trial_upper ⟨i,by omega⟩)
  push_cast at hw
  exact hw

theorem rate_cap : 2*(process.rate:ℝ) ≤ 12800353/10^6 := by
  change 2*(rate:ℝ) ≤ _
  rw [rate_eq]
  linarith only [(abs_le.mp sharp).2]

theorem diagonal {E : Info.Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) (hs : Curvature.shortfall E.warning ≤ 4/10000) :
    Curvature.design.Covers E (Blind.diag E) process.rate :=
  Curvature.covers rate_cap h (prior_enclosure hp) hs

end ThreeSat.Link

