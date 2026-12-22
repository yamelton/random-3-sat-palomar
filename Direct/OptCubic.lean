module
public import Direct.OptUpdate
import all Direct.OptUpdate
@[expose] public section


/-! The clause cost on a line of mixtures is a cubic polynomial.
All mixed coefficients are finite under the same integrability assumption. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


def cost3 (ν ξ μ : Survey) :=
  ∑' j : ℕ, (moment ν (j+1) * moment ξ (j+1) * moment μ (j+1)) / (j+1:ℝ)

variable {ν ξ μ : Survey} {t : ℝ}

theorem triple_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u*v*w ≤ u^3 + v^3 + w^3 := by
  have he : u^3 + v^3 + w^3 - 3*u*v*w =
      (u+v+w)*((u-v)^2 + (u-w)^2 + (v-w)^2)/2 := by ring
  have h : 0 ≤ (u+v+w)*((u-v)^2 + (u-w)^2 + (v-w)^2)/2 := by positivity
  linarith only [he,h,mul_nonneg (mul_nonneg hu hv) hw]

theorem cost3_sum (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) (hμ : Integrable clauseLog (triples μ)) :
    HasSum (fun j : ℕ => (moment ν (j+1) * moment ξ (j+1) * moment μ (j+1)) / (j+1:ℝ))
      (cost3 ν ξ μ) := by
  apply Summable.hasSum
  have hs := ((clause_series ν hν).add (clause_series ξ hξ)).add (clause_series μ hμ)
  apply Summable.of_nonneg_of_le _ _ hs.summable
  · intro j
    exact div_nonneg (mul_nonneg (mul_nonneg (moment_bounds _ _).1 (moment_bounds _ _).1)
      (moment_bounds _ _).1) (by positivity)
  intro j
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (triple_le (moment_bounds _ _).1 (moment_bounds _ _).1
    (moment_bounds _ _).1) (by positivity)

theorem cost3_swap (ν ξ : Survey) : cost3 ν ξ ν = cost3 ν ν ξ := by
  unfold cost3
  apply tsum_congr
  intro j
  ring

def slope (ν ξ : Survey) (t : ℝ) :=
  (-1 + t - t^2/3)*clauseCost ν + (1-t)^2*cost3 ν ν ξ +
    (t*(1-t)*cost3 ν ξ ξ + t^2/3*clauseCost ξ)

theorem slope_zero (ν ξ : Survey) :
    slope ν ξ 0 = cost3 ν ν ξ - clauseCost ν := by unfold slope; ring

theorem mix_cost (ht : t ∈ Icc (0:ℝ) 1) (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) :
    Integrable clauseLog (triples (mix ν ξ ht)) ∧
    clauseCost (mix ν ξ ht) = clauseCost ν + 3*t*slope ν ξ t := by
  have hs := (((clause_series ν hν).mul_left ((1-t)^3)).add
    ((cost3_sum hν hν hξ).mul_left (3*t*(1-t)^2))).add
    (((cost3_sum hν hξ hξ).mul_left (3*t^2*(1-t))).add
      ((clause_series ξ hξ).mul_left (t^3)))
  have he : HasSum (fun j : ℕ => moment (mix ν ξ ht) (j+1)^3 / (j+1:ℝ))
      ((1-t)^3 * clauseCost ν + 3*t*(1-t)^2 * cost3 ν ν ξ +
        (3*t^2*(1-t)*cost3 ν ξ ξ + t^3 * clauseCost ξ)) := by
    refine hs.congr_fun ?_
    intro j
    rw [mix_moment]
    ring
  have hi := log_of_series he.summable
  exact ⟨hi, ((clause_series _ hi).unique he).trans (by unfold slope; ring)⟩

theorem mix_admissible (ht : t ∈ Ico (0:ℝ) 1) (hν : Admissible ν)
    (hξ : Integrable clauseLog (triples ξ)) :
    Admissible (mix ν ξ (Ico_subset_Icc_self ht)) := by
  refine ⟨?_,(mix_cost _ hν.2 hξ).1⟩
  have h := mix_moment ν ξ (Ico_subset_Icc_self ht) 1
  have hp := mul_pos (sub_pos.mpr ht.2) (moment_pos hν 1)
  have he := add_pos_of_pos_of_nonneg hp (mul_nonneg ht.1 (moment_bounds ξ 1).1)
  rw [← h] at he
  simpa only [moment, moments,pow_one] using he

end Random3SAT.Optimal
