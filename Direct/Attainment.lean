module
public import Direct.Margin
import all Direct.Margin
@[expose] public section



/-! A single balanced law at R gives a witness for every c ≥ R.
No fixed point identity is needed in this construction. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

variable {c R t : ℝ} {ν : Survey}

theorem log_of_series (hs : Summable (fun j : ℕ => moment ν (j+1)^3 / (j+1:ℝ))) :
    Integrable clauseLog (triples ν) := by
  apply integrable_neg_iff.mp
  apply (ThreeSat.Mean.series (μ:=triples ν) (g:=-clauseLog)
    (fun j => (triple_moment ν (j+1)).div (j+1:ℝ)) ?_ ?_ hs).integrable
  · intro j x
    exact div_nonneg (pow_nonneg (prod_nonneg fun i _ => (x i).2.1) _) (by positivity)
  intro x
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg (prod_nonneg fun i _ => (x i).2.1)]
  rw [Fin.prod_univ_three]
  exact (ThreeSat.Stability.mul_mem (ThreeSat.Stability.mul_mem (x 0).2
    (Ico_subset_Icc_self (x 1).2)) (Ico_subset_Icc_self (x 2).2)).2

theorem dilute_admissible (ht : t ∈ Icc (0:ℝ) 1) (ht₀ : 0 < t)
    (hν : Admissible ν) : Admissible (dilute ν ht) := by
  refine ⟨?_, log_of_series (dilute_clause_sum ν ht hν.2).summable⟩
  have h := dilute_moment ν ht 0
  simp [moment, moments] at h
  exact h.symm ▸ mul_pos ht₀ hν.1

theorem attain (hR : 0 < R) (hc : R ≤ c)
    (hν : Admissible ν) (hz : trialScore R ν = 0) :
    ∃ μ : Survey, Admissible μ ∧ trialScore c μ = 2*c*(1-Real.sqrt (c/R))*clauseCost μ := by
  have cp := hR.trans_le hc
  obtain ⟨ht,he⟩ := fraction ⟨hR.le,hc⟩ cp
  let t := Real.sqrt (R/c)
  have ht₀ : 0 < t := Real.sqrt_pos.mpr (div_pos hR cp)
  let μ := dilute ν ht
  have ha : Admissible μ := dilute_admissible ht ht₀ hν
  have hcost : clauseCost μ = t^3*clauseCost ν :=
    (clause_series μ ha.2).unique (dilute_clause_sum ν ht hν.2)
  have hsite : siteCost c μ = siteCost R ν :=
    (site_sum μ cp.le (site_of_clause ha.2 c).1).unique
      (dilute_site_sum ν ht hR.le (site_of_clause hν.2 R).1 he)
  have hu : Real.sqrt (c/R)*t = 1 := by
    unfold t
    rw [← Real.sqrt_mul (div_pos cp hR).le, div_mul_div_cancel₀ hR.ne',
      div_self cp.ne', Real.sqrt_one]
  have hv : siteCost R ν = 2*R*clauseCost ν :=
    (sub_eq_zero.mp hz).symm
  refine ⟨μ,ha,?_⟩
  unfold trialScore
  rw [hsite,hcost,hv]
  calc
    _ = 2*c*(t^3 - t^2)*clauseCost ν := by rw [← he]; unfold t; ring
    _ = _ := by linear_combination 2*c*t^2*clauseCost ν * hu

end Random3SAT.Direct
