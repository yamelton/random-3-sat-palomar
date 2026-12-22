module
public import SPAnalysis.FiveMean
import all SPAnalysis.FiveMean
public import SPAnalysis.SmallFieldProfile
import all SPAnalysis.SmallFieldProfile
public import SPAnalysis.SevenInvariance
import all SPAnalysis.SevenInvariance
public import SPAnalysis.CommonInvariance
import all SPAnalysis.CommonInvariance
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace SurveyPropagation.Common

private theorem six_mean {t : ℝ} (ht : t ∈ domain 6) {x : Law} (hx : inClass 6 x) :
    (1-p 6)/2 ≤ moment (update 6 (by decide) t.toNNReal x) 1 := by
  let ρ := countRate 6 t.toNNReal
  let z := Real.exp (-(ρ:ℝ)*(moment x 1)^5)
  have hd : 64*Real.log 2-2 ≤ t ∧ t ≤ 64*Real.log 2 := by norm_num [domain,leftDensity,rightDensity] at ht ⊢; exact ht
  have rt : (ρ:ℝ)=6*t/2 := by simp [ρ,countRate,max_eq_left (density_pos 6 (by decide) t ht).le]
  have low : 6*(64*Real.log 2-2)/2 ≤ (ρ:ℝ) := by rw [rt]; linarith only [hd.1]
  have mean : (63/128:ℝ) ≤ moment x 1 := (show 63/128 ≤ (1-p 6)/2 by norm_num [p]).trans hx.1
  have tmp := mul_le_mul low (pow_le_pow_left₀ (by norm_num) mean 5) (by positivity) ρ.coe_nonneg
  have v : 6*Real.log 2-1/2 ≤ (ρ:ℝ)*(moment x 1)^5 := by
    linarith only [tmp,Real.log_two_gt_d9,Real.log_two_lt_d9]
  have e := Real.exp_le_exp.mpr (neg_le_neg v)
  have exp6 : Real.exp (-(6*Real.log 2))=(1/64:ℝ) := by
    rw [Real.exp_neg,show 6*Real.log 2=(6:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]; norm_num
  rw [show -(6*Real.log 2-1/2)= -(6*Real.log 2)+1/2 by ring,Real.exp_add,exp6] at e
  have eh := Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at eh
  have zu : z ≤ 5/192 := by dsimp [z]; rw [neg_mul]; linarith only [e,eh]
  have sq := pow_le_pow_left₀ (Real.exp_pos _).le zu 2
  have out := update_mean_lower 6 (by decide) t.toNNReal x
  change (1-(z+z^2)/2)/2 ≤ _ at out
  norm_num [p]; linarith only [out,zu,sq]

private theorem five_six_inverse {k : ℕ} (sm : k=5 ∨ k=6) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) :
    finiteInverse (update k (by omega) t.toNNReal x) ∧ inverseMoment (update k (by omega) t.toNNReal x) ≤ 11/4 := by
  let ρ := countRate k t.toNNReal
  have inv := inverse_update k (by omega) t.toNNReal x hx.2.2.1
  have hd := (five_six_field_scales sm ht hx).1
  change (ρ:ℝ)*warningTail k x ≤ _ at hd
  refine ⟨inv.1,?_⟩
  rw [inv.2]
  change 1+Real.exp ((ρ:ℝ)*warningTail k x)-Real.exp (-(ρ:ℝ)*(moment x 1)^(k-1)) ≤ _
  rcases sm with rfl|rfl
  · have top : (ρ:ℝ) ≤ 80*Real.log 2 := by
      have h := ht.2
      rw [rightDensity,if_neg (by decide : ¬(5:ℕ)=3)] at h
      have rt : (ρ:ℝ)=5*t/2 := by simp [ρ,countRate,max_eq_left (density_pos 5 (by decide) t ht).le]
      norm_num at h; rw [rt]; linarith only [h]
    have mean : moment x 1 ≤ 1/2 := by simpa [b] using hx.2.1 1 (by decide)
    have m := mul_le_mul top (pow_le_pow_left₀ (moment_nonneg x _) mean 4) (by positivity) (by linarith only [Real.log_two_gt_d9])
    have v : -(5*Real.log 2) ≤ -(ρ:ℝ)*(moment x 1)^4 := by linarith only [m]
    have bot := Real.exp_le_exp.mpr v
    have base : Real.exp (-(5*Real.log 2))=(1/32:ℝ) := by
      rw [Real.exp_neg,show 5*Real.log 2=(5:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]; norm_num
    rw [base] at bot
    have u := Real.exp_le_exp.mpr (show (ρ:ℝ)*warningTail 5 x ≤ 573/1000 by simpa using hd)
    have e := Real.exp_bound' (x := 573/1000) (by norm_num) (by norm_num) (n := 7) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    change 1+Real.exp ((ρ:ℝ)*warningTail 5 x)-Real.exp (-(ρ:ℝ)*(moment x 1)^4) ≤ 11/4
    linarith only [bot,u,e]
  · have u := Real.exp_le_exp.mpr (show (ρ:ℝ)*warningTail 6 x ≤ 1/4 by simpa using hd)
    have e := Real.exp_bound' (x := 1/4) (by norm_num) (by norm_num) (n := 4) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    linarith only [u,e,Real.exp_pos (-(ρ:ℝ)*(moment x 1)^(6-1:ℕ))]

/-- The actual update preserves the full common class at all densities
of H_k for every k from five onward. -/
theorem all_invariant {k : ℕ} (hk : 5 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) : inClass k (update k (by omega) t.toNNReal x) := by
  by_cases sm : k=5 ∨ k=6
  · refine ⟨?_,fun h hh => five_six_output_moments sm ht hx h hh,five_six_inverse sm ht hx⟩
    rcases sm with rfl|rfl
    · exact Fourier.five_output_mean ht hx
    · exact six_mean ht hx
  · by_cases seven : k=7
    · subst k; exact seven_invariant ht hx
    · exact large_invariant (by omega) ht hx

end SurveyPropagation.Common

