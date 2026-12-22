module
public import SPAnalysis.CommonInverse
import all SPAnalysis.CommonInverse
public import SPAnalysis.FieldBounds
import all SPAnalysis.FieldBounds
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators

namespace SurveyPropagation.Common

private theorem seven_tail {x : Law} (hx : inClass 7 x) : warningTail 7 x < 373/1000000 := by
  have mass := hasSum_moments x hx.2.2.1
  have tails := ((hasSum_nat_add_iff' 5).mpr mass).tsum_eq
  have base : 1 ≤ ∑ i ∈ Finset.range 5, moment x i := by
    calc 1 = moment x 0 := by simp [moment]
         _ ≤ _ := Finset.single_le_sum (fun i _ => moment_nonneg x i) (by decide : 0 ∈ Finset.range 5)
  have mt : (∑' j, moment x (j+5)) ≤ 7/4 := by linarith only [tails,base,hx.2.2.2]
  have calcH (n : ℕ) (hn : 1 ≤ n) := pow_le_pow_left₀ (moment_nonneg x n) (hx.2.1 n hn) 6
  have sumP := (warning_tail 6 (by decide) x hx.2.2.1).summable
  have tailP := (summable_nat_add_iff 3).mpr sumP
  have index (j : ℕ) : j+3+2=j+5 := by omega
  simp only [index] at tailP
  have cmp (j : ℕ) : (moment x (j+5))^6 ≤ (b 7 5)^5*moment x (j+5) := by
    have pos := moment_nonneg x (j+5)
    have ub := (moment_antitone x (show 5 ≤ j+5 by omega)).trans (hx.2.1 5 (by decide))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos ub 5) pos
  have bpos : 0 ≤ (b 7 5)^5 := pow_nonneg (b_nonneg (by decide) _) _
  have sb := tailP.tsum_le_tsum cmp (((summable_nat_add_iff 5).mpr mass.summable).mul_left ((b 7 5)^5))
  rw [tsum_mul_left] at sb
  have fin := sumP.sum_add_tsum_nat_add 3
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,index] at fin
  have e : warningTail 7 x ≤ b 7 2^6+b 7 3^6+b 7 4^6+(b 7 5)^5*(7/4) := by
    change (∑' j, moment x (j+2)^6) ≤ _
    linarith only [fin,(sb.trans (mul_le_mul_of_nonneg_left mt bpos)),calcH 2 (by decide),
      calcH 3 (by decide),calcH 4 (by decide)]
  exact e.trans_lt (by norm_num [b,epsilon,p])

/-- The seven-SAT estimates use only four head moments and the common
inverse cap. No numerical Fourier approximation is needed. -/
theorem seven_invariant {t : ℝ} (ht : t ∈ domain 7) {x : Law} (hx : inClass 7 x) :
    inClass 7 (update 7 (by decide) t.toNNReal x) := by
  let ρ := countRate 7 t.toNNReal
  let s := (ρ:ℝ)*warningTail 7 x
  let u := Real.exp (-(ρ:ℝ)*(moment x 1)^6)
  have hd : 128*Real.log 2-2 ≤ t ∧ t ≤ 128*Real.log 2 := by
    norm_num [domain,leftDensity,rightDensity] at ht ⊢; exact ht
  have pos_t : 0 ≤ t := by linarith only [hd.1,Real.log_two_gt_d9]
  have rate : (ρ:ℝ) = 7*t/2 := by simp [ρ,countRate,max_eq_left pos_t]
  have bound_s : s < 116/1000 := by
    have ratemax : (ρ:ℝ) ≤ 7*128*(6932/10000)/2 := by
      rw [rate]; linarith only [hd.2,Real.log_two_lt_d9]
    have tmp := mul_le_mul ratemax (seven_tail hx).le
      (show 0 ≤ warningTail 7 x from tsum_nonneg (fun j => pow_nonneg (moment_nonneg _ _) _)) (by norm_num)
    dsimp [s]; linarith only [tmp]
  have es : Real.exp s < 1+2*epsilon 7 := by
    have lower := Real.add_one_le_exp (-s)
    rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at lower
    norm_num [epsilon,p]
    nlinarith only [lower,mul_pos (sub_pos.mpr bound_s) (Real.exp_pos s)]
  have mean := pow_le_pow_left₀ (show 0 ≤ (1-p 7)/2 by norm_num [p]) hx.1 6
  norm_num [p] at mean
  have e₀ : 7*Real.log 2-3/7 ≤ (ρ:ℝ)*(moment x 1)^6 := by
    have tmp := mul_le_mul (show (7*(128*Real.log 2-2))/2 ≤ (ρ:ℝ) by rw [rate]; linarith only [hd.1]) mean
      (by positivity) ρ.coe_nonneg
    linarith only [tmp,Real.log_two_gt_d9,Real.log_two_lt_d9]
  have ubd : u ≤ (7/4)/128 := by
    have ex := Real.exp_le_exp.mpr (neg_le_neg e₀)
    have e3 := Real.add_one_le_exp (-(3/7:ℝ))
    rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at e3
    have tr : Real.exp (-(7*Real.log 2))=(1/128:ℝ) := by
      rw [Real.exp_neg,show 7*Real.log 2 = (7:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
    rw [show -(7*Real.log 2-3/7)=-(7*Real.log 2)+3/7 by ring,Real.exp_add,tr,←neg_mul] at ex
    dsimp [u]; linarith only [ex,e3]
  have rc := inverse_update 7 (by decide) t.toNNReal x hx.2.2.1
  refine ⟨?_,?_,rc.1,?_⟩
  · have m := update_mean_lower 7 (by decide) t.toNNReal x
    change (1-(u+u^2)/2)/2 ≤ _ at m
    have us := mul_self_le_mul_self (Real.exp_pos _).le ubd
    norm_num [p]
    nlinarith only [m,ubd,us]
  · intro h hh
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    let c := (1/2:ℝ)^(n+1)
    have cmax : c ≤ 1/2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.succ_pos n)
    have m := update_power_upper 7 (by decide) t.toNNReal x hx.2.2.1 n
    change _ ≤ c+(1/2-c)*((Real.exp s-1)/2) at m
    change _ ≤ c+epsilon 7*(1/2-c)
    have eqn := mul_le_mul_of_nonneg_left (show (Real.exp s-1)/2 ≤ epsilon 7 by linarith only [es]) (sub_nonneg.mpr cmax)
    linarith only [m,eqn]
  · rw [rc.2]
    change 1+Real.exp s-u ≤ _
    norm_num [epsilon,p] at es
    linarith only [es,show 0 < u from Real.exp_pos _]

end SurveyPropagation.Common
