module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import Direct.Augmented
import all Direct.Augmented
@[expose] public section


/-! A subcritical interpolation bound contradicts the cost of the new warnings. This argument uses a finite positive increment. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

open OAI.FixedClauseThreshold (limitingCenter)

theorem subcritical {r : ℝ} (hr : 0 ≤ r) {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message)) (hz : Zero r ν)
    (a : ℝ≥0) (ha : r+2*a/3 < limitingCenter 3) :
    2*r*cost ν + 2*poissonPMFReal a 1 * cost ν ≤ 2*(r+2*a/3)*cost ν := by
  have hs := site_series hr hz
  have ht := hs.add (((enlarged_series hr hf hz).sub hs).mul_left (2*poissonPMFReal a 1))
  rw [add_sub_cancel_left] at ht
  apply le_of_tendsto ht.tendsto_sum_nat
  filter_upwards with H
  let d : ℝ≥0 := ⟨r+2*a/3, by positivity⟩
  have hu := Upper.finite_partial_bound (ν : Measure Message) (r:=d) ha
    (clause_series ν hz.2.1) H
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro j _
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (site_step hr ν a (j+1)) (show (0:ℝ) ≤ j+1 by positivity))
  ring

theorem upper {r : ℝ} (hr : 0 ≤ r) {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message))
    (hm : 0 < ∫ x, (x:ℝ) ∂(ν : Measure Message)) (hz : Zero r ν) :
    limitingCenter 3 ≤ r := by
  by_contra! hlt
  obtain ⟨δ,hδ,hu⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/3)
    (sub_pos.mpr hlt))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  let a : ℝ≥0 := ⟨δ,hδ.le⟩
  have ha : r + 2*a/3 < limitingCenter 3 := by
    change r + 2*δ/3 < _
    linarith only [hδ,h₂]
  have hv := subcritical hr hf hz a ha
  have he : 2/3 < Real.exp (-δ) := by
    linarith only [h₁,Real.add_one_le_exp (-δ)]
  have hp := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he hδ)
    (cost_pos ν hz.2.1 hm)
  simp [poissonPMFReal,a] at hv
  change 2*r*cost ν + 2*(Real.exp (-δ)*δ)*cost ν ≤ 2*(r+2*δ/3)*cost ν at hv
  linarith only [hp,hv]

end Random3SAT.Direct

