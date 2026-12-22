module
public import SPAnalysis.ThreeBlock
import all SPAnalysis.ThreeBlock
public import SPAnalysis.CommonWeights
import all SPAnalysis.CommonWeights
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace SurveyPropagation.Common

private theorem six_seven_exp {k : ℕ} (hk : 6 ≤ k) (hi : k ≤ 7) {t : ℝ} (ht : t ∈ domain k) {x : Law} (hx : inClass k x) :
    Real.exp (-(countRate k t.toNNReal:ℝ)*(moment x 1)^(k-1)) ≤ z k := by
  let L := ((2:ℝ)^k*Real.log 2-2)
  have tlo : L ≤ t := by simpa only [L,leftDensity,if_neg (by omega : k≠3)] using ht.1
  have ρlo : (k:ℝ)*L/2 ≤ (countRate k t.toNNReal:ℝ) := by
    simp [countRate,max_eq_left (density_pos k (by omega) t ht).le]; gcongr
  have m0 : 0 ≤ (1-p k)/2 := by
    have h := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (n := k)
    exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have lp : 0 ≤ (k:ℝ)*L/2 := by
    have l0 : 0 ≤ L := by dsimp [L]; interval_cases k <;> norm_num <;> linarith only [Real.log_two_gt_d9]
    positivity
  have lb : ((k-1:ℕ):ℝ)*Real.log 2 ≤ (k:ℝ)*L/2*((1-p k)/2)^(k-1) := by
    unfold L; interval_cases k <;> norm_num [p] <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have rhs := mul_le_mul ρlo (pow_le_pow_left₀ m0 hx.1 (k-1)) (pow_nonneg m0 _) (NNReal.coe_nonneg _)
  apply (Real.exp_le_exp.mpr (show _ ≤ -(((k-1:ℕ):ℝ)*Real.log 2) by linarith only [lb,rhs])).trans_eq
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  interval_cases k <;> norm_num [z,p]

theorem common_mixed_damping {k : ℕ} (hk : 6 ≤ k) {t : ℝ} (ht : t ∈ domain k) {x y : Law}
    (hx : inClass k x) (hy : inClass k y) (s : Icc (0:ℝ) 1) :
    Real.exp (-(countRate k t.toNNReal:ℝ)*moment (mixedWarnings
      (productLaw (k-1) (by omega) y) (productLaw (k-1) (by omega) x) s) 1) ≤ z k := by
  by_cases large : 8 ≤ k
  · exact Response.mixed_at large ht hx hy s
  have hu := six_seven_exp hk (by omega) ht hx
  have hv := six_seven_exp hk (by omega) ht hy
  rw [mixedWarnings_moment,productLaw_moment,productLaw_moment]
  let X := (moment x 1)^(k-1)
  let Y := (moment y 1)^(k-1)
  have lower : min X Y ≤ (1-(s:ℝ))*Y+(s:ℝ)*X := by
    have a := mul_le_mul_of_nonneg_left (min_le_right X Y) (sub_nonneg.mpr s.2.2)
    have b := mul_le_mul_of_nonneg_left (min_le_left X Y) s.2.1
    linarith only [a,b]
  have comp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left lower (neg_nonpos.mpr (NNReal.coe_nonneg (countRate k t.toNNReal))))
  rcases le_total X Y with xy|yx
  · rw [min_eq_left xy] at comp; exact comp.trans hu
  · rw [min_eq_right yx] at comp; exact comp.trans hv

theorem common_gram_sections {k : ℕ} (hk : 6 ≤ k) {ρ : ℝ≥0} {w : Law}
    (hz : Real.exp (-(ρ:ℝ)*moment w 1) ≤ z k) (s : Finset ℕ) (g : Fourier.ModeSpace) :
    (∑ j ∈ s, amplitude k*metricScale k j*(inner ℝ (Fourier.attenuationMap ρ w (Fourier.unitCoord j)) g)^2) ≤
      factor k*‖g‖^2 := by
  let A := amplitude k
  let τ := A*weight k 4
  let d (i : ℕ) := A*weight k (i+1)
  let σ := Fourier.threeBound (z k) (d 0) (d 1) (d 2)
  have km : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<k by omega))
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have A0 : 0 ≤ A := by unfold A amplitude; positivity
  have w0 (i : ℕ) (hi : 1 ≤ i) : 0 ≤ weight k i := pow_nonneg (b_nonneg hi _) _
  have dw (i : ℕ) : 0 ≤ d i := mul_nonneg A0 (w0 _ (by omega))
  have z0 : 0 ≤ z k := (Real.exp_pos _).le.trans hz
  have ss : 0 ≤ σ := (mul_nonneg (add_nonneg (by positivity) (sq_nonneg _)) (dw 0)).trans (le_max_left _ _)
  have sumBound : τ+σ = factor k := by
    unfold τ σ Fourier.threeBound d factor A
    conv_rhs => rw [mul_add,mul_max_of_nonneg _ _ A0]
    congr 1
    apply congrArg₂ max <;> ring
  rw [←sumBound]
  apply Fourier.all_finite_sections ρ w 3 _ d dw (mul_nonneg A0 (w0 4 (by decide))) ss
  · intro i
    have h := mul_le_mul_of_nonneg_left (scale_le_envelope k i) A0
    by_cases hi : i<3
    · rw [if_pos hi]; exact h.trans (le_add_of_nonneg_left (mul_nonneg A0 (w0 _ (by decide))))
    · rw [if_neg hi,add_zero]
      exact h.trans (mul_le_mul_of_nonneg_left (common_weight_antitone hk (by decide) (by omega)) A0)
  · intro c
    exact Fourier.three_weighted_columns ρ w hz d c dw (mul_le_mul_of_nonneg_left (common_weight_antitone hk (by decide) (by decide)) A0)

end SurveyPropagation.Common
