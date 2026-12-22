module
public import SPAnalysis.CommonInverse
import all SPAnalysis.CommonInverse
public import SPAnalysis.FieldBounds
import all SPAnalysis.FieldBounds
@[expose] public section


noncomputable section
open Set
open scoped NNReal

namespace SurveyPropagation.Common

private theorem kp_upper {k : ℕ} (hk : 8 ≤ k) : (k:ℝ)*p k ≤ 1/32 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [p]
  | succ k hk ih =>
    have hn : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hp : 0 ≤ p k := by unfold p; positivity
    rw [show p (k+1) = p k / 2 by unfold p; rw [pow_succ]; ring,Nat.cast_add_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp]

private theorem p_small {k : ℕ} (hk : 8 ≤ k) : p k ≤ 1/256 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  norm_num at h; exact h

private theorem no_warning_bound {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) :
    Real.exp (-(countRate k t.toNNReal : ℝ)*(moment x 1)^(k-1)) ≤ (4/3)*p k := by
  let L := Real.log 2
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hp : 0 < p k := by unfold p; positivity
  have kn : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have p1 := p_small hk
  have rate := ht.1
  simp [leftDensity, show k ≠ 3 by omega] at rate
  have lo : 0 ≤ L - 2*p k := by dsimp only [L]; linarith only [p1,Real.log_two_gt_d9]
  have inv : (2:ℝ)^k*p k=1 := by unfold p; rw [←mul_pow]; norm_num
  have smallpow : (1/2:ℝ)^(k-1)=2*p k := by
    unfold p
    rw [show k=(k-1)+1 by omega] at ⊢
    simp only [Nat.add_sub_cancel,pow_succ]; ring
  have bnd : ((k-1:ℕ):ℝ)*(k:ℝ)*p k ≤ 27/121 := by
    have e := eps_loss hk
    unfold epsilon at e
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith only [e]
  have bern : 1-((k-1:ℕ):ℝ)*p k ≤ (1-p k)^(k-1) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -p k by linarith) (k-1)
  have loss : (k:ℝ)*L-1/4 ≤ k*(L-2*p k)*(1-((k-1:ℕ):ℝ)*p k) := by
    have c := mul_le_mul_of_nonneg_right bnd hL
    have bp := mul_nonneg (mul_nonneg (Nat.cast_nonneg (k-1)) kn.le) (sq_nonneg (p k))
    have lm : L < 7/10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith only [c,bp,kp_upper hk,lm]
  have middle := mul_le_mul_of_nonneg_left bern (mul_nonneg kn.le lo)
  have rate0 : (k:ℝ)*((2:ℝ)^k*L-2)/2 ≤ countRate k t.toNNReal := by
    have tt := (le_max_left t 0)
    simp [countRate]
    nlinarith only [mul_nonneg kn.le (sub_nonneg.mpr rate),mul_nonneg kn.le (sub_nonneg.mpr tt)]
  have μ0 : (0:ℝ) ≤ (1-p k)/2 := by linarith only [p1]
  have high := pow_le_pow_left₀ μ0 hx.1 (k-1)
  have product := mul_le_mul rate0 high (pow_nonneg μ0 _) (countRate k t.toNNReal).coe_nonneg
  have eqn : (k:ℝ)*((2:ℝ)^k*L-2)/2 * ((1-p k)/2)^(k-1)
      = k*(L-2*p k)*(1-p k)^(k-1) := by
    rw [show (1-p k)/2=(1-p k)*(1/2) by ring,mul_pow,smallpow]
    linear_combination (k:ℝ)*L*(1-p k)^(k-1)*inv
  have full := (loss.trans middle).trans (eqn ▸ product)
  have ee := Real.exp_le_exp.mpr (neg_le_neg full)
  have e1 := Real.add_one_le_exp (-(1/4:ℝ))
  rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at e1
  have e2 : Real.exp (-(k:ℝ)*L) = p k := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    unfold p; rw [div_pow]; simp
  rw [show -((k:ℝ)*L-1/4) = -(k:ℝ)*L+1/4 by ring,Real.exp_add,e2] at ee
  have et := mul_le_mul_of_nonneg_left (show Real.exp (1/4) ≤ 4/3 by linarith only [e1]) hp.le
  simpa only [neg_mul,mul_comm (p k)] using ee.trans et

/-- Bound on the mean Poisson sign factor for a common-class input. -/
theorem mean_factor_bound {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) :
    Real.exp (-(countRate k t.toNNReal : ℝ)*(moment x 1)^(k-1)) ≤ (4/3)*p k :=
  no_warning_bound hk ht hx

/-- The complete common class in Appendix A.2 is invariant for every k ≥ 8.
Both estimates on moments are for the actual SP law. -/
theorem large_invariant {k : ℕ} (hk : 8 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) : inClass k (update k (by omega) t.toNNReal x) := by
  obtain ⟨fini,inv⟩ := large_inverse_cap hk ht hx
  refine ⟨?_,?_,fini,inv.le⟩
  · have lb := update_mean_lower k (by omega) t.toNNReal x
    let u := Real.exp (-(countRate k t.toNNReal : ℝ)*(moment x 1)^(k-1))
    change (1-(u+u^2)/2)/2 ≤ _ at lb
    have hu : u ≤ (4/3)*p k := no_warning_bound hk ht hx
    have up : u ≤ 1/2 := by linarith only [hu,p_small hk]
    have pos : 0 ≤ u := (Real.exp_pos _).le
    nlinarith only [lb,hu,mul_le_mul_of_nonneg_left up pos]
  · intro h hh
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    let s := (countRate k t.toNNReal : ℝ)*warningTail k x
    let z := (k:ℝ)*p k
    have kn : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have zp : 0 < z := mul_pos kn (by dsimp [p]; positivity)
    have hs : s < (223/100)*z := by simpa [s,z,mul_assoc] using large_rate_tail hk ht hx
    have zu : z ≤ 1/32 := kp_upper hk
    have small : s < 7/100 := by linarith only [hs,zu]
    have ex := Real.add_one_le_exp (-s)
    rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at ex
    have vb : (Real.exp s - 1)/2 ≤ epsilon k := by
      change (Real.exp s - 1)/2 ≤ (121/100)*k*p k
      rw [mul_assoc]
      change _ ≤ (121/100)*z
      by_contra! neg
      have prod := mul_lt_mul_of_pos_left (show 1+(242/100)*z < Real.exp s by linarith only [neg])
        (show 0 < 1-s by linarith only [small])
      have zs := mul_le_mul_of_nonneg_left small.le zp.le
      nlinarith only [prod,ex,hs,zs,zp]
    have m := update_power_upper k (by omega) t.toNNReal x hx.2.2.1 n
    let c := (1/2:ℝ)^(n+1)
    have cu : c ≤ 1/2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.succ_pos n)
    change _ ≤ c+(1/2-c)*((Real.exp s-1)/2) at m
    exact m.trans (by unfold b; change _ ≤ c+epsilon k*(1/2-c)
                      linarith only [mul_le_mul_of_nonneg_left vb (sub_nonneg.mpr cu)])

end SurveyPropagation.Common
