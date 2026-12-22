module
public import SPAnalysis.Common
import all SPAnalysis.Common
public import SPAnalysis.Statement
import all SPAnalysis.Statement
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SurveyPropagation.Common

/-- The error term in the inverse-moment recursion is a sum over orders
at least two. -/
def warningTail (k : ℕ) (x : Law) := ∑' j : ℕ, (moment x (j+2))^(k-1)

private theorem pow_sum (k : ℕ) (hk : 2 < k) (x : Law) (hi : finiteInverse x) :
    Summable (fun j : ℕ => (moment x j)^(k-1)) := by
  have law := finiteInverse_productLaw (k-1) (by omega) x hi
  exact (hasSum_moments _ law).summable.congr (fun j => productLaw_moment _ _ _ j)

theorem inverse_warning_tail (k : ℕ) (hk : 2 < k) (x : Law) (hi : finiteInverse x) :
    inverseMoment (productLaw (k-1) (by omega) x) - 1 - (moment x 1)^(k-1)
      = warningTail k x := by
  rw [←productLaw_moment (k-1) (by omega) x 1]
  exact (warning_tail (k-1) (by omega) x hi).tsum_eq.symm

theorem eps_loss {k : ℕ} (hk : 8 ≤ k) :
    ((k:ℝ)-1)*epsilon k ≤ 27/100 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [epsilon,p]
  | succ k hk ih =>
    have hn : (8:ℝ) ≤ k := by exact_mod_cast hk
    have hp : 0 ≤ p k := by unfold p; positivity
    unfold epsilon at ih ⊢
    rw [show p (k+1) = p k / 2 by unfold p; rw [pow_succ]; ring,Nat.cast_add_one]
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-3 by linarith) (mul_nonneg (Nat.cast_nonneg k) hp)]

private theorem small_eps {k : ℕ} (hk : 8 ≤ k) : epsilon k ≤ epsilon 8 := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (eps_step (by omega)).trans ih

private theorem cap_power {k : ℕ} (hk : 8 ≤ k) :
    (1+epsilon k)^(k-1) ≤ 100/73 := by
  let e := epsilon k
  have he : 0 ≤ e := epsilon_nonneg _
  have hprev : e ≤ 1 := (small_eps hk).trans (by norm_num [epsilon,p])
  have hi : 0 < 1+e := by linarith
  have one : 1-e ≤ (1+e)⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ hi]
    nlinarith [sq_nonneg e]
  have b := one_add_mul_le_pow (show -2 ≤ -e by linarith) (k-1)
  have loss : ((k-1:ℕ):ℝ)*e ≤ 27/100 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]; exact eps_loss hk
  have left : (73/100:ℝ) ≤ (1-e)^(k-1) := by
    simp only [mul_neg,←sub_eq_add_neg] at b
    linarith only [b,loss]
  have cmp := pow_le_pow_left₀ (sub_nonneg.mpr hprev) one (k-1)
  rw [inv_pow] at cmp
  have result := left.trans cmp
  rw [inv_eq_one_div,le_div_iff₀ (pow_pos hi _)] at result
  change (1+e)^(k-1) ≤ _
  linarith only [result]

/-- A uniform bound for the actual warning moments. The third moment
and the remaining first powers control the entire tail after order two. -/
theorem large_warning_bound {k : ℕ} (hk : 8 ≤ k) {x : Law} (hx : inClass k x) :
    (4:ℝ)^(k-1)*warningTail k x < 8/5 := by
  obtain ⟨_,profile,hi,inv⟩ := hx
  have c2 := profile 2 (by decide)
  have c3 := profile 3 (by decide)
  have c3small : moment x 3 ≤ 7/50 := by
    unfold b at c3
    have es := small_eps hk
    have e8 : epsilon 8 = 121/3200 := by norm_num [epsilon,p]
    rw [e8] at es
    norm_num at c3
    linarith
  have a : (4*moment x 2)^(k-1) ≤ 100/73 := by
    apply le_trans _ (cap_power hk)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (moment_nonneg _ _))
      (by norm_num [b] at c2; linarith) _
  have mass := hasSum_moments x hi
  have first := mass.summable.sum_add_tsum_nat_add 3
  rw [mass.tsum_eq] at first
  simp [Finset.sum_range_succ,show moment x 0=1 by simp [moment]] at first
  have mt : ∑' i, moment x (i+3) ≤ 7/4 := by
    linarith only [first,inv,moment_nonneg x 1,moment_nonneg x 2]
  let C : ℝ := (7/50:ℝ)^(k-2)
  have bound (i : ℕ) : (moment x (i+3))^(k-1) ≤ C*moment x (i+3) := by
    have lo := moment_nonneg x (i+3)
    have coeff := pow_le_pow_left₀ lo ((moment_antitone x (show 3 ≤ i+3 by omega)).trans c3small) (k-2)
    rw [show k-1=k-2+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right coeff lo
  have sumP := pow_sum k (by omega) x hi
  have upper := ((summable_nat_add_iff 3).mpr sumP).tsum_le_tsum bound
    (((summable_nat_add_iff 3).mpr mass.summable).mul_left C)
  rw [tsum_mul_left] at upper
  have tail_bound := upper.trans (mul_le_mul_of_nonneg_left mt (show 0 ≤ C by dsimp [C]; positivity))
  have split := ((summable_nat_add_iff 2).mpr sumP).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,zero_add,Nat.add_assoc] at split
  change _ = warningTail k x at split
  have t := mul_le_mul_of_nonneg_left tail_bound (show 0 ≤ (4:ℝ)^(k-1) by positivity)
  have iden : (4:ℝ)^(k-1)*(C*(7/4))=7*(14/25:ℝ)^(k-2) := by
    dsimp [C]
    rw [show k-1=k-2+1 by omega,pow_succ]
    calc _ = 7*((4:ℝ)^(k-2)*(7/50:ℝ)^(k-2)) := by ring
         _ = _ := by rw [←mul_pow]; norm_num
  rw [iden] at t
  have geo := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 14/25)
    (by norm_num : (14/25:ℝ) ≤ 1) (show 6 ≤ k-2 by omega)
  rw [←split,mul_add,←mul_pow]
  nlinarith only [a,t,geo]

/-- The compound-Poisson variance majorant has the size needed by the
higher moment profile, uniformly on the full prescribed density interval. -/
theorem large_rate_tail {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) :
    (countRate k t.toNNReal : ℝ)*warningTail k x < (223/100)*(k:ℝ)*p k := by
  have hdom : 0 < t := by
    have hl := ht.1
    simp [leftDensity, show k ≠ 3 by omega] at hl
    have p8 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    have mul := mul_le_mul_of_nonneg_right p8 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    norm_num at mul
    nlinarith only [hl,mul,Real.log_two_gt_d9]
  have ph : 0 < p k := by unfold p; positivity
  have kn : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have th : t ≤ (2:ℝ)^k*Real.log 2 := by simpa [rightDensity,show k ≠ 3 by omega] using ht.2
  have Jnon : 0 ≤ warningTail k x := tsum_nonneg fun j => pow_nonneg (moment_nonneg _ _) _
  have powers : (4:ℝ)^(k-1)*(4*p k) = (2:ℝ)^k := by
    rw [←mul_assoc,←pow_succ,show k-1+1=k by omega]
    unfold p
    rw [←mul_pow]; norm_num
  have rate : (countRate k t.toNNReal : ℝ) = (k:ℝ)*t/2 := by
    simp [countRate,max_eq_left hdom.le]
  have scaled := mul_lt_mul_of_pos_left (large_warning_bound hk hx)
    (show 0 < 2*(k:ℝ)*p k*Real.log 2 by positivity)
  have coeff := mul_lt_mul_of_pos_right Real.log_two_lt_d9 (mul_pos kn ph)
  have maxrate := mul_le_mul_of_nonneg_left th (mul_nonneg kn.le Jnon)
  rw [rate]
  rw [←powers] at maxrate
  have positive := mul_pos kn ph
  nlinarith only [maxrate,scaled,coeff,positive]

theorem large_inverse_cap {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) :
    finiteInverse (update k (by omega) t.toNNReal x) ∧
      inverseMoment (update k (by omega) t.toNNReal x) < 11/4 := by
  have recursion := inverse_update k (by omega) t.toNNReal x hx.2.2.1
  refine ⟨recursion.1,?_⟩
  rw [recursion.2]
  change 1 + Real.exp ((countRate k t.toNNReal : ℝ)*warningTail k x) - _ < _
  let u := (countRate k t.toNNReal : ℝ)*warningTail k x
  have es := small_eps hk
  rw [show epsilon 8 = 121/3200 by norm_num [epsilon,p]] at es
  have ub : u < 1/4 := by
    dsimp [u]; unfold epsilon at es; linarith only [large_rate_tail hk ht hx,es]
  have lower := Real.add_one_le_exp (-u)
  rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at lower
  have bound : Real.exp u < 7/4 := by
    nlinarith only [lower,mul_pos (sub_pos.mpr ub) (Real.exp_pos u)]
  have last := Real.exp_pos (-(countRate k t.toNNReal : ℝ)*(moment x 1)^(k-1))
  dsimp [u] at bound
  linarith

end SurveyPropagation.Common
