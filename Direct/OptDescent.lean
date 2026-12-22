module
public import Direct.OptCut
import all Direct.OptCut
@[expose] public section


/-! If the survey map changes the law, moving a sufficiently small
fraction toward its image strictly decreases the score. The gap is a
sum of squares, with a strictly positive weight at every order. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


variable {ν ξ : Survey} {c t : ℝ}

def discrepancy (ν ξ : Survey) := clauseCost ν - 2*cost3 ν ν ξ + cost3 ν ξ ξ

theorem discrepancy_sum (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) :
    HasSum (fun j : ℕ => moment ν (j+1) * (moment ν (j+1) - moment ξ (j+1))^2 / (j+1:ℝ))
      (discrepancy ν ξ) := by
  refine (((clause_series ν hν).sub ((cost3_sum hν hν hξ).mul_left 2)).add
    (cost3_sum hν hξ hξ)).congr_fun ?_
  intro j
  ring

theorem discrepancy_pos (ha : Admissible ν) (hξ : Integrable clauseLog (triples ξ))
    (h : ν ≠ ξ) : 0 < discrepancy ν ξ := by
  by_contra! hle
  apply h
  apply moment_ext
  rintro (_|j)
  · rw [moment_zero, moment_zero]
  have h₀ := le_hasSum (discrepancy_sum ha.2 hξ) j (fun n _ =>
    div_nonneg (mul_nonneg (moment_bounds _ _).1 (sq_nonneg _)) (by positivity))
  by_contra hne
  exact (div_pos (mul_pos (moment_pos ha (j+1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (by positivity)).not_ge (h₀.trans hle)

theorem descent_cut (hc : 0 ≤ c) (hν : Integrable clauseLog (triples ν))
    {d : ℝ} (hd : d < discrepancy ν (update c ν)) :
    ∃ K : ℕ, slope ν (update c ν) 0 + (siteCost c ν + cost3 ν ν (update c ν)) + d <
      insertionCut c ν (update c ν) 0 K := by
  have he : slope ν (update c ν) 0 + (siteCost c ν + cost3 ν ν (update c ν)) + d <
      siteCost c ν + cost3 ν (update c ν) (update c ν) := by
    rw [slope_zero]
    unfold discrepancy at hd
    linarith
  exact ((insertionCut_lim hc hν (update_finite hc hν)).eventually
    (lt_mem_nhds he)).exists

theorem descent (hc : 0 < c) (ha : Admissible ν) {d : ℝ}
    (hd : d < discrepancy ν (update c ν)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ht : t ∈ Icc (0:ℝ) 1,
      Admissible (mix ν (update c ν) ht) ∧
      trialScore c (mix ν (update c ν) ht) < trialScore c ν - 6*c*t*d := by
  let ξ := update c ν
  obtain ⟨K,hK⟩ := descent_cut hc.le ha.2 hd
  let Q : ℝ → ℝ := fun t => slope ν ξ t + (siteCost c ν + cost3 ν ν ξ) -
    (1-t)*insertionCut c ν ξ t K
  have hq : Q 0 < -d := by
    simp only [Q, sub_zero, one_mul, ξ]
    linarith
  have hcont : Continuous Q := by
    have hu := insertionCut_cont c ν ξ K
    unfold Q slope
    fun_prop
  have hq' := (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
    (hcont.tendsto 0)).eventually (gt_mem_nhds hq)
  filter_upwards [hq', Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t h₁ ht
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hu := update_finite hc.le ha.2
  refine ⟨Ico_subset_Icc_self ht',mix_admissible ht' ha hu,?_⟩
  have h₂ : Q t < -d := h₁
  have h₃ := mul_lt_mul_of_pos_left h₂ (mul_pos (mul_pos (by norm_num : (0:ℝ)<6) hc) ht.1)
  have he := (score_change hc.le (Ico_subset_Icc_self ht') ha.2 hu K).trans_lt h₃
  linarith only [he]

end Random3SAT.Optimal
