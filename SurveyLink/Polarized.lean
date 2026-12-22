module
public import SurveyLink.Rho
import all SurveyLink.Rho
public import SurveyLink.Spectrum
import all SurveyLink.Spectrum
public import SurveyLink.Interior
import all SurveyLink.Interior
public import ThreeSat.Profile.Check
import all ThreeSat.Profile.Check
public import ThreeSat.Coordinate.Height
import all ThreeSat.Coordinate.Height
@[expose] public section


/-! The quantitative information comparison near complete revelation,
with the constants checked at the selected survey. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


def trueWarning := productLaw 2 (by decide) survey

theorem near_warning : Hardy.Near (trueWarning : Measure Message)
    (warning : Measure Message) (3/10^11) := by
  intro n
  cases n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact sq_nonneg _
  | succ n =>
    change ∑ i ∈ Finset.range (n+1), (moment trueWarning i - moment warning i)^2 ≤ _
    rw [Finset.sum_range_succ']
    have moment_zero (ν : Law) : moment ν 0 = 1 := by simp [moment]
    simp only [trueWarning,warning,productLaw_moment,moment_zero,sub_self,zero_pow
      (by decide : 2 ≠ 0),add_zero]
    have he := sum_le_hasSum (Finset.range n) (fun j _ => (sq_nonneg _ : 0 ≤ pairErr (j+1)))
      pair_series.hasSum
    exact he.trans (pair_bound.trans (by linarith only [rho_bound]))

theorem accurate_field :
    Reference.Accurate process.data.μ coarse (22/10^11) := by
  rw [← process.signs]
  change Reference.Accurate (fieldsAt rate
    (((survey : Measure Message).prod (survey : Measure Message)).map Tree.strength))
    coarse (22/10^11)
  rw [product_two]
  exact Hardy.accurate rate_error near_warning
    (finiteInverse_productLaw _ _ _ cap.1) (finiteInverse_productLaw _ _ _ trial_cap.1)
    law_realizes

theorem schur_check : Polarized.SchurCheck process := Profile.check accurate_field

theorem polarized {E : Info.Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) (he : Polarized.height E.warning ≤ 7/1000) :
    E.difference process.rate rSP ≤ 0 :=
  Polarized.comparison spectrum schur_check h hp upper_rate rate_eq he

theorem polarized_region {E : Info.Experiment} (hp : E.prior = process.data.ν)
    (h : E.Calibrated) (he : Coordinate.H E.warning ≤ 5/1000) :
    E.difference process.rate rSP ≤ 0 :=
  Coordinate.polarized spectrum schur_check h hp upper_rate rate_eq he

end ThreeSat.Link
