module
public import Direct.OptInsert
import all Direct.OptInsert
@[expose] public section


/-! Bound the change in the site series from below. The constant
term and the possible loss are summed exactly. The new mixed contribution
has nonnegative terms, so it is safe to truncate only that part. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


variable {ν ξ : Survey} {c t : ℝ}

def insertionCut (c : ℝ) (ν ξ : Survey) (t : ℝ) (K : ℕ) :=
  ∑ j ∈ range K, insertAt c ν ξ t (j+1) * field c ν (j+1) / (j+1:ℝ)

theorem insertionCut_cont (c : ℝ) (ν ξ : Survey) (K : ℕ) :
    Continuous (fun t => insertionCut c ν ξ t K) := by
  unfold insertionCut
  exact continuous_finset_sum _ (fun j _ =>
    ((insert_cont ν ξ c (j+1)).mul continuous_const).div_const _)

theorem insertionCut_lim (hc : 0 ≤ c) (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) :
    Tendsto (insertionCut c ν ξ 0) atTop (𝓝 (siteCost c ν + cost3 ν ξ (update c ν))) :=
  (insert_sum hc hν hξ).tendsto_sum_nat

theorem one_term (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1) (ν ξ : Survey) (j : ℕ) :
    6*c*t*(1-t) * (insertAt c ν ξ t (j+1) * field c ν (j+1) / (j+1:ℝ)) ≤
      field c (mix ν ξ ht) (j+1)^2 / (j+1:ℝ) - field c ν (j+1)^2 / (j+1:ℝ) +
      6*c*t * (insertAt c ν ν 0 (j+1) * field c ν (j+1) / (j+1:ℝ)) := by
  have h := mul_le_mul_of_nonneg_right (comparison ν ξ hc ht (j+1))
    (field_nonneg ν hc (j+1))
  have p := sq_nonneg (field c (mix ν ξ ht) (j+1) - field c ν (j+1))
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h,p]) (by positivity)

theorem site_change (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1)
    (hν : Integrable clauseLog (triples ν)) (hξ : Integrable clauseLog (triples ξ)) (K : ℕ) :
    6*c*t*(1-t) * insertionCut c ν ξ t K ≤
      siteCost c (mix ν ξ ht) - siteCost c ν +
      6*c*t * (siteCost c ν + cost3 ν ν (update c ν)) := by
  have hl (μ : Survey) (hi : Integrable clauseLog (triples μ)) :
      HasSum (fun j : ℕ => field c μ (j+1)^2 / (j+1:ℝ)) (siteCost c μ) :=
    site_sum μ hc (site_of_clause hi c).1
  have hs := ((hl (mix ν ξ ht) (mix_cost ht hν hξ).1).sub (hl ν hν)).add
    ((insert_sum hc hν hν).mul_left (6*c*t))
  unfold insertionCut
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => one_term hc ht ν ξ j)).trans
    (sum_le_hasSum _ ?_ hs)
  intro j _
  apply le_trans _ (one_term hc ht ν ξ j)
  have := ht.1
  have := sub_nonneg.mpr ht.2
  exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (insert_nonneg ν ξ hc _ _)
    (field_nonneg ν hc _)) (by positivity))

theorem score_change (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1)
    (hν : Integrable clauseLog (triples ν)) (hξ : Integrable clauseLog (triples ξ)) (K : ℕ) :
    trialScore c (mix ν ξ ht) - trialScore c ν ≤
      6*c*t*(slope ν ξ t + (siteCost c ν + cost3 ν ν (update c ν)) -
        (1-t)*insertionCut c ν ξ t K) := by
  unfold trialScore
  rw [(mix_cost ht hν hξ).2]
  linarith only [site_change hc ht hν hξ K]

end Random3SAT.Optimal
