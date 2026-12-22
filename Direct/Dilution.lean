module
public import Criterion.Variational
import all Criterion.Variational
public import Direct.Site
import all Direct.Site
@[expose] public section


/-! Retaining an input with probability t scales the clause cost by t³.
The site cost is unchanged when the new density d satisfies d t² = c. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

variable {c d t : ℝ} (ν : Survey) (ht : t ∈ Icc (0:ℝ) 1)

theorem dilute_moment (j : ℕ) :
    moment (dilute ν ht) (j+1) = t * moment ν (j+1) := by
  let z : Message := ⟨0, by simp⟩
  let f : Message → ℝ := fun x => (x:ℝ)^(j+1)
  have he : Integrable f (Measure.dirac z) := integrable_dirac (by simp)
  have hi : Integrable f (ν : Measure Message) := (expectation ν (j+1)).integrable
  change (∫ x, f x ∂(ENNReal.ofReal (1-t) • Measure.dirac z +
    ENNReal.ofReal t • (ν : Measure Message))) = _
  rw [integral_add_measure (he.smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal ht.1, smul_eq_mul, smul_eq_mul]
  simp [z, f, moment, moments]

theorem moment_zero : moment ν 0 = 1 := by simp [moment,moments]

theorem dilute_gap (k : ℕ) :
    gapMoment (moment (dilute ν ht)) k - 1 =
      t^2 * (gapMoment (moment ν) k - 1) := by
  unfold gapMoment row
  rw [sum_range_succ', sum_range_succ']
  simp only [dilute_moment, moment_zero, one_pow, mul_one, ThreeSat.Upper.signedChoose,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem dilute_response (h : d*t^2 = c) (k : ℕ) :
    response d (moment (dilute ν ht)) k = response c (moment ν) k := by
  unfold response
  congr 1
  funext i
  rw [signMoment, signMoment, dilute_gap, ← h]
  congr 1
  ring

theorem dilute_clause_sum (hi : Integrable clauseLog (triples ν)) :
    HasSum (fun j : ℕ => moment (dilute ν ht) (j+1)^3 / (j+1:ℝ)) (t^3 * clauseCost ν) := by
  simp_rw [dilute_moment, mul_pow, mul_div_assoc]
  exact (clause_series ν hi).mul_left (t^3)

theorem site_sum (hc : 0 ≤ c) (hi : Integrable siteLog (sides c ν)) :
    HasSum (fun j : ℕ => response c (moment ν) (j+1)^2 / (j+1:ℝ)) (siteCost c ν) := by
  apply log_series range_gap (gap_mean hc ν)
  simp_rw [gap_eq]
  exact ⟨hi.neg,integral_neg _⟩

theorem dilute_site_sum (hc : 0 ≤ c) (hi : Integrable siteLog (sides c ν)) (h : d*t^2 = c) :
    HasSum (fun j : ℕ => response d (moment (dilute ν ht)) (j+1)^2 / (j+1:ℝ)) (siteCost c ν) := by
  simp_rw [dilute_response ν ht h]
  exact site_sum ν hc hi

end Random3SAT.Direct
