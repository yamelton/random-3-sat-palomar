module
public import SPAnalysis.SmallInvariance
import all SPAnalysis.SmallInvariance
public import SPAnalysis.LargeContraction
import all SPAnalysis.LargeContraction
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal

namespace SurveyPropagation.Common

def momentCap (k j : ℕ) : ℝ := min (b k (j+1)) (1/((j:ℝ)+1))
def metricScale (k j : ℕ) : ℝ := momentCap k j^(k-2)
def metricWeight (k j : ℕ) : ℝ := metricScale k j/((j:ℝ)+1)

theorem cap_positive (k j : ℕ) : 0 < momentCap k j := by
  have pow := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega : 1 ≤ j+1)
  rw [pow_one] at pow
  exact lt_min (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (epsilon_nonneg _) (sub_nonneg.mpr pow))) (by positivity)

theorem scale_pos (k j : ℕ) : 0 < metricScale k j := pow_pos (cap_positive ..) _
theorem metric_weight_pos (k j : ℕ) : 0 < metricWeight k j := div_pos (scale_pos ..) (by positivity)

theorem class_cap {k : ℕ} {x : Law} (hx : inClass k x) (j : ℕ) : moment x (j+1) ≤ momentCap k j := by
  apply le_min (hx.2.1 (j+1) (by omega))
  rcases j with _|j
  · have b := hx.2.1 1 le_rfl; norm_num [Common.b] at b ⊢; linarith only [b]
  · have h := simple_inverse_moment x hx.2.2.1 (j+1) (by omega)
    push_cast at h ⊢
    apply h.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have cap := hx.2.2.2
    nlinarith only [mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (j:ℝ)+1+1)]

theorem scale_le_envelope (k j : ℕ) : metricScale k j ≤ weight k (j+1) :=
  pow_le_pow_left₀ (cap_positive ..).le (min_le_left ..) _

theorem weight_summable {k : ℕ} (hk : 3 ≤ k) : Summable (metricWeight k) := by
  have shifted : Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Response.tower,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using! Response.tower_sum.1
  apply Summable.of_nonneg_of_le (fun j => (metric_weight_pos k j).le) _ shifted
  intro j
  let H := (j:ℝ)+1
  have hp : 0 < H := by dsimp [H]; positivity
  have h1 : 1 ≤ H := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have a := cap_positive k j
  have ub : momentCap k j ≤ 1/H := min_le_right .. 
  have le1 := ub.trans ((div_le_one hp).mpr h1)
  have p1 : metricScale k j ≤ momentCap k j := by
    simpa only [pow_one] using! pow_le_pow_of_le_one a.le le1 (by omega : 1 ≤ k-2)
  have sc : metricScale k j ≤ 1/H := p1.trans ub
  change metricScale k j/H ≤ 1/H^2
  exact (div_le_div_of_nonneg_right sc hp.le).trans_eq (by ring)

theorem common_weight_antitone {k : ℕ} (hk : 6 ≤ k) {i j : ℕ} (pos : 1 ≤ i) (hij : i ≤ j) : weight k j ≤ weight k i := by
  have he : epsilon k ≤ 1 := by
    have step : epsilon k ≤ epsilon 6 := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (eps_step (by omega)).trans ih
    exact step.trans (by norm_num [epsilon,p])
  have pw := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hij
  apply pow_le_pow_left₀ (b_nonneg (by omega) k)
  unfold b
  nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr pw)]

theorem density_rate (k : ℕ) (hk : 6 ≤ k) {t : ℝ} (ht : t ∈ domain k) :
    0 < amplitude k ∧ (countRate k t.toNNReal:ℝ)*((k-1:ℕ):ℝ) ≤ amplitude k := by
  have a : 1 ≤ k := by omega
  have kr : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have top := ht.2
  rw [rightDensity,if_neg (by omega : k≠3)] at top
  have hl : Real.log 2 ≤ 694/1000 := by linarith only [Real.log_two_lt_d9]
  have eqn : (countRate k t.toNNReal:ℝ) = (k:ℝ)*t/2 := by simp [countRate,max_eq_left (density_pos k (by omega) t ht).le]
  rw [eqn,Nat.cast_sub a,Nat.cast_one]
  dsimp only [amplitude]
  have km : 0 < (k:ℝ)-1 := sub_pos.mpr kr
  have K : 0 < (k:ℝ) := lt_trans zero_lt_one kr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (k:ℝ)*((2:ℝ)^k*(694/1000))/2*((k:ℝ)-1) := by
      have tl := top.trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^k))
      gcongr
    _ = _ := by ring

end SurveyPropagation.Common
