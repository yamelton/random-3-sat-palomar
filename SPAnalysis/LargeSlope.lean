module
public import SPAnalysis.Common
import all SPAnalysis.Common
public import SPAnalysis.Envelope
import all SPAnalysis.Envelope
@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SurveyPropagation.Common

theorem kp_le {k : ℕ} (hk : 11 ≤ k) : (k : ℝ) * p k ≤ 11 / 2048 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [p]
  | succ k hk ih =>
    have hn : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hp : 0 ≤ p k := by unfold p; positivity
    rw [show p (k+1) = p k / 2 by unfold p; rw [pow_succ]; ring, Nat.cast_add_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp]

private theorem slope_tail_constant {k : ℕ} (hk : 11 ≤ k) :
    (7 / 8 : ℝ) * (13 / 50 : ℝ)^(k-1) < p k / 100 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [p]
  | succ k hk ih =>
    rw [show k+1-1 = (k-1)+1 by omega, pow_succ,
      show p (k+1) = p k / 2 by unfold p; rw [pow_succ]; ring]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 13/50) (k-1)]

private theorem second_cap_large {k : ℕ} (hk : 11 ≤ k) : b k 2 ≤ b 11 2 := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (cap_step (by omega) (by decide)).trans ih

/-- Uniform bounds on the real expected clause cost, evaluated at any
law of the common invariant class. -/
theorem clauseSlope_bounds {k : ℕ} (hk : 11 ≤ k) {x : Law} (hx : inClass k x) :
    (98 / 100 : ℝ)*p k < clauseSlope k (by omega) x ∧
    clauseSlope k (by omega) x < (101 / 100 : ℝ)*p k := by
  obtain ⟨mean,profile,fin,inv⟩ := hx
  have hp : 0 < p k := by unfold p; positivity
  have hp1 : p k ≤ 1 := by unfold p; exact pow_le_one₀ (by norm_num) (by norm_num)
  have series := clause_series k (by omega) x fin
  have val : (∑' j, slopeTerm k x j) = clauseSlope k (by omega) x := series.tsum_eq
  constructor
  · have bern : 1 - k*p k ≤ (1-p k)^k := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -p k by linarith) k
    have meanPow := pow_le_pow_left₀ (show 0 ≤ (1-p k)/2 by linarith) mean k
    have identity : ((1-p k)/2)^k = (1-p k)^k * p k := by unfold p; rw [← mul_pow]; congr 1; ring
    rw [identity] at meanPow
    rw [← val]
    exact lt_of_lt_of_le (lt_of_lt_of_le (by nlinarith [mul_pos (show 0 < 1-(k:ℝ)*p k-98/100 by linarith [kp_le hk]) hp] :
      (98/100:ℝ)*p k < (1-(k:ℝ)*p k)*p k) (mul_le_mul_of_nonneg_right bern hp.le))
      (meanPow.trans (mean_pow_le_slope k x series.summable))
  · have b₂ : b k 2 ≤ 13/50 := by
      exact (second_cap_large hk).trans (by norm_num [b,epsilon,p])
    have first : moment x 1 ≤ 1/2 := by simpa [b] using profile 1 (by decide)
    let C := (13 / 50 : ℝ)^(k-1)/2
    have Cnon : 0 ≤ C := by dsimp [C]; positivity
    have bound (j : ℕ) : slopeTerm k x (j+1) ≤ C * moment x (j+2) := by
      have low := moment_nonneg x (j+2)
      have up := (moment_antitone x (show 2 ≤ j+2 by omega)).trans ((profile 2 (by decide)).trans b₂)
      have he := pow_le_pow_left₀ low up (k-1)
      have v := mul_le_mul_of_nonneg_right he low
      rw [←pow_succ,show k-1+1=k by omega] at v
      change (moment x (j+2))^k / ((j+2:ℕ):ℝ) ≤ _
      have d : (2:ℝ) ≤ (j+2:ℕ) := by exact_mod_cast (show 2 ≤ j+2 by omega)
      calc _ ≤ (moment x (j+2))^k/2 :=
             div_le_div_of_nonneg_left (pow_nonneg low _) (by norm_num) d
           _ ≤ _ := by dsimp [C]; linarith only [v]
    have mass := hasSum_moments x fin
    have tail := (summable_nat_add_iff 2).mpr mass.summable
    have mass_eq := mass.summable.sum_add_tsum_nat_add 2
    have mass_le : ∑' j, moment x (j+2) ≤ 7/4 := by
      simp [Finset.sum_range_succ,mass.tsum_eq,show moment x 0=1 by simp [moment]] at mass_eq
      linarith [moment_nonneg x 1]
    have tails := ((summable_nat_add_iff 1).mpr series.summable).tsum_le_tsum bound (tail.mul_left C)
    rw [tsum_mul_left] at tails
    have split := series.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one,val] at split
    have head : slopeTerm k x 0 ≤ p k := by
      simpa [p,slopeTerm] using pow_le_pow_left₀ (moment_nonneg _ _) first k
    have endBound := mul_le_mul_of_nonneg_left mass_le Cnon
    dsimp [C] at endBound tails
    linarith only [split, head,tails,endBound,slope_tail_constant hk]

end SurveyPropagation.Common
