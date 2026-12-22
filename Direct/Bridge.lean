module
public import Direct.Fields
import all Direct.Fields
public import Criterion.Lower
import all Criterion.Lower
@[expose] public section


/-! Translate the conditions for the elementary survey update into the process and information inequalities. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

variable {r : ℝ} {ν : Survey}

theorem mean_eq (ν : Survey) :
    moment ν 1 = ∫ x, (x:ℝ) ∂(ν : Measure Message) := by simp [moment,moments]

theorem signs_mean (r : ℝ) (ν : Survey) :
    (∫ U : Factor, (U:ℝ) ∂signs ν (rate r)) =
    Real.exp (-(rate r:ℝ) * (moment ν 1)^2) := by
  have he := (power_mean ν (rate r) 1).eq
  have hw := (absence_mean ν 1).eq
  have hz := ((Mean.const (warnings ν) 1).sub (warning_moment ν 1)).eq
  simp only [pow_one] at he hw hz
  rw [he,← hw,hz]
  congr 1
  ring

theorem signs_le (hr : 63/10 ≤ (rate r:ℝ)) (hm : 428/1000 < moment ν 1) :
    (∫ U : Factor, (U:ℝ) ∂signs ν (rate r)) ≤ moment ν 1 := by
  have hx : 1 ≤ (rate r:ℝ)*moment ν 1 ^ 2 :=
    le_trans (by norm_num : (1:ℝ) ≤ 63/10 * (428/1000)^2)
      (mul_le_mul hr (pow_le_pow_left₀ (by norm_num) hm.le _) (by positivity) (by positivity))
  rw [signs_mean,neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have he := Real.exp_le_exp.mpr hx
  have hu := mul_le_mul (Real.exp_one_gt_d9.le.trans he) hm.le (by norm_num) (Real.exp_pos _).le
  linarith only [hu]

theorem pair_measure (ν : Survey) :
    ((ν : Measure Message).prod (ν : Measure Message)).map strength = warnings ν := by
  have h := measurePreserving_finTwoArrow (ν : Measure Message)
  rw [← h.map_eq,Measure.map_map strength_meas h.measurable]
  rfl

theorem stability_iff (hr : 0 ≤ r) {A : ThreeSat.Stability.Data}
    (hν : A.ν = (ν : Measure Message)) (hμ : A.μ = signs ν (rate r)) :
    Stability r ν ↔ ThreeSat.Stability.Stable A (rate r) := by
  have he : A.joint = branches r ν := by
    rw [ThreeSat.Stability.Data.joint,ThreeSat.Stability.Data.law,hν,hμ,branches,sides_eq]
  rw [ThreeSat.Stability.Stable,he,hν,rate_eq hr,show 2*(3*r/2) = 3*r by ring,
    Stability,← mean_eq ν]
  rfl

theorem site_failure (E : ThreeSat.Info.Experiment) {a : ℝ≥0}
    (ha : (a:ℝ) = 3*r/2) :
    siteFailure r E.law = (E.site a).law := by
  unfold siteFailure
  rw [← ha, Real.toNNReal_coe]
  rfl

theorem functional_eq (E : ThreeSat.Info.Experiment) {a : ℝ≥0}
    (ha : (a:ℝ) = 3*r/2) :
    functional r E.law = E.value a r := by
  rw [functional,site_failure E ha]
  rfl

theorem information_iff {P : Process} (hν : P.data.ν = (ν : Measure Message))
    (ha : (P.rate:ℝ) = 3*r/2) :
    Information r ν ↔ ThreeSat.Info.Information P r := by
  constructor
  · intro h E hp hm
    rw [← functional_eq E ha]
    exact h E.law E.prob (hp.trans hν) hm
  intro h ρ hρ he hc
  let E := ThreeSat.Info.ofPrior (P:=P) ρ (he.trans hν.symm)
  exact (functional_eq E ha).trans_le (h E (he.trans hν.symm) hc)

theorem balance_of_zero {P : Process} (hν : P.data.ν = (ν : Measure Message))
    (hμ : P.data.μ = signs ν (rate r)) (hz : Zero r ν) : ThreeSat.Info.Balanced P r := by
  have hc : ThreeSat.Info.secondCost P = cost ν := by
    rw [ThreeSat.Info.secondCost,hν]
    exact (clause_series ν hz.2.1).tsum_eq
  rw [ThreeSat.Info.Balanced,hc,ThreeSat.Info.firstCost,ThreeSat.Stability.Data.law,hμ]
  change (∫ p, -siteLog p ∂sides r ν) = _
  rw [integral_neg,hz.2.2,cost,mul_neg]
  rfl

end Random3SAT.Direct

