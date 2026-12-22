module
public import SPAnalysis.Common
import all SPAnalysis.Common
@[expose] public section


noncomputable section
namespace SurveyPropagation.Response

private def coefficient (k : ℕ) : ℝ :=
  4*Common.p k*(1/2:ℝ)^(k-2)+12*(13/50:ℝ)^(k-2)+4*(13/100:ℝ)^(k-6)
def largeCost (k : ℕ) : ℝ := (k:ℝ)^2*(2:ℝ)^k/2*coefficient k

private theorem step {k : ℕ} (hk : 16 ≤ k) : largeCost (k+1) ≤ largeCost k := by
  have c0 : 0 ≤ coefficient k := by unfold coefficient Common.p; positivity
  have rat : coefficient (k+1) ≤ (13/50:ℝ)*coefficient k := by
    unfold coefficient Common.p
    rw [show k+1-2=k-2+1 by omega,show k+1-6=k-6+1 by omega]
    simp only [pow_succ]
    nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) k) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (k-2)),pow_nonneg (by norm_num : (0:ℝ) ≤ 13/100) (k-6)]
  have k16 : (16:ℝ) ≤ k := by exact_mod_cast hk
  have factor : (((k:ℝ)+1)^2*2)*(13/50) ≤ (k:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr k16) (show 0 ≤ (k:ℝ)+16 by positivity)]
  unfold largeCost
  rw [Nat.cast_succ,pow_succ]
  calc
    _ ≤ ((k:ℝ)+1)^2*((2:ℝ)^k*2)/2*((13/50)*coefficient k) :=
      mul_le_mul_of_nonneg_left rat (by positivity)
    _ = (((k:ℝ)+1)^2*2*(13/50))*((2:ℝ)^k/2*coefficient k) := by ring
    _ ≤ (k:ℝ)^2*((2:ℝ)^k/2*coefficient k) := mul_le_mul_of_nonneg_right factor (by positivity)
    _ = _ := by ring

theorem largeCost_bound {k : ℕ} (hk : 16 ≤ k) : largeCost k ≤ 3/4 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [largeCost,coefficient,Common.p]
  | succ k hk ih => exact (step hk).trans ih

theorem normalized_cost (k : ℕ) :
    largeCost k = (k:ℝ)^2*(2:ℝ)^k/2*(4*Common.p k*(1/2:ℝ)^(k-2)+
      2*(6*(13/50:ℝ)^(k-2)+2*(13/100:ℝ)^(k-6))) := by unfold largeCost coefficient; ring

end SurveyPropagation.Response
