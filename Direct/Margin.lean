module
public import Direct.LogBound
import all Direct.LogBound
public import ThreeSat.Lower
import all ThreeSat.Lower
@[expose] public section


/-! The partial sums are continuous in the density. Extend the
interpolation bound to the threshold, then thin the trial law. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

variable {c d t : ℝ} {ν : Survey}

theorem boundary_partial {L : ℝ}
    (hl : HasSum (fun j : ℕ => moment ν (j+1)^3 / (j+1:ℝ)) L) (H : ℕ) :
    (∑ j ∈ range H, response (limitingCenter 3) (moment ν) (j+1)^2 / (j+1:ℝ)) ≤
      2 * limitingCenter 3 * L := by
  let R := limitingCenter 3
  have hp : 0 < R := ThreeSat.limit_isThreshold.1
  let T (d : ℝ) := ∑ j ∈ range H, response d (moment ν) (j+1)^2 / (j+1:ℝ)
  have hc : Continuous T := by
    unfold T response row signMoment
    fun_prop
  have hs : IsClosed {d | T d ≤ 2*d*L} := isClosed_le hc (by fun_prop)
  have he : Ico (0:ℝ) R ⊆ {d | T d ≤ 2*d*L} := by
    intro d hd
    exact ThreeSat.Upper.finite_partial_bound (ν : Measure Message)
      (r:=⟨d,hd.1⟩) hd.2 hl H
  have hu := closure_minimal he hs
  rw [closure_Ico hp.ne] at hu
  exact hu (right_mem_Icc.mpr hp.le)

theorem thin_bound (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1)
    (h : limitingCenter 3 * t^2 = c) (hi : Integrable clauseLog (triples ν))
    (hj : Integrable siteLog (sides c ν)) :
    siteCost c ν ≤ 2*c*t*clauseCost ν := by
  have hu := le_of_tendsto (dilute_site_sum ν ht hc hj h).tendsto_sum_nat
    (Eventually.of_forall (boundary_partial (dilute_clause_sum ν ht hi)))
  exact hu.trans_eq (by rw [← h]; ring)

theorem fraction {c R : ℝ} (hc : c ∈ Icc (0:ℝ) R) (hR : 0 < R) :
    Real.sqrt (c/R) ∈ Icc (0:ℝ) 1 ∧ R*(Real.sqrt (c/R))^2 = c := by
  refine ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one hR).mpr hc.2)⟩, ?_⟩
  rw [Real.sq_sqrt (div_nonneg hc.1 hR.le), mul_div_cancel₀ _ hR.ne']

theorem trial_bound (hc : c ∈ Icc (0:ℝ) (limitingCenter 3))
    (hi : Integrable clauseLog (triples ν))
    (hj : Integrable siteLog (sides c ν)) :
    2*c*(1-Real.sqrt (c/limitingCenter 3))*clauseCost ν ≤ trialScore c ν := by
  obtain ⟨ht,he⟩ := fraction hc ThreeSat.limit_isThreshold.1
  unfold trialScore
  linarith only [thin_bound hc.1 ht he hi hj]

theorem trial_pos (hc : 0 < c) (hlt : c < limitingCenter 3)
    (hν : Admissible ν) : 0 < trialScore c ν := by
  have hL : 0 < clauseCost ν := cost_pos ν hν.2 hν.1
  have ht : 0 < 1 - Real.sqrt (c/limitingCenter 3) := by
    rw [sub_pos, Real.sqrt_lt' one_pos, one_pow, div_lt_one ThreeSat.limit_isThreshold.1]
    exact hlt
  exact lt_of_lt_of_le (by positivity) (trial_bound ⟨hc.le,hlt.le⟩ hν.2 (site_of_clause hν.2 c).1)

theorem trial_zero (hz : Zero c ν) : trialScore c ν = 0 := by
  unfold trialScore clauseCost siteCost
  rw [hz.2.2]
  ring

theorem upper_of_trial (hc : 0 < c) (hν : Admissible ν) (h : trialScore c ν ≤ 0) :
    limitingCenter 3 ≤ c := le_of_not_gt fun hlt => (trial_pos hc hlt hν).not_ge h

end Random3SAT.Direct
