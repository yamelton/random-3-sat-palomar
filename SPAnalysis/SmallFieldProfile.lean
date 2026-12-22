module
public import SPAnalysis.GaussianField
import all SPAnalysis.GaussianField
public import SPAnalysis.GaussianComparison
import all SPAnalysis.GaussianComparison
public import SPAnalysis.SmallFieldSums
import all SPAnalysis.SmallFieldSums
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SurveyPropagation.Common

private theorem gauss_numbers (s : ℝ≥0) (hs : 0 < s) (u d e target : ℝ)
    (up : 0 < u) (dp : 0 < d)
    (ucheck : 1+2*(4/5:ℝ)*s ≤ (u⁻¹)^2)
    (dcheck : (d⁻¹)^2 ≤ 1+4*(4/5:ℝ)*s)
    (ec : Real.exp (2*s/(1+4*(4/5:ℝ)*s)) ≤ e)
    (check : target ≤ 2*(39/40:ℝ)*u-(39/40:ℝ)^2/2*d*(1+e)) :
    target ≤ ∫ z : ℝ, (Real.cosh z)⁻¹^2 ∂gaussianReal 0 s := by
  let U := (Real.sqrt (1+2*(4/5:ℝ)*s))⁻¹
  let D := (Real.sqrt (1+4*(4/5:ℝ)*s))⁻¹
  have uu : u ≤ U := (le_inv_comm₀ up (Real.sqrt_pos.mpr (by positivity))).2
    ((Real.sqrt_le_left (inv_pos.mpr up).le).2 ucheck)
  have dd : D ≤ d := (inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) dp).2
    ((Real.le_sqrt (inv_pos.mpr dp).le (by positivity)).2 dcheck)
  have rhs := Gaussian.sech2_lower s hs (by norm_num : (0:ℝ) < 4/5) (39/40)
  change 2*(39/40:ℝ)*U-(39/40:ℝ)^2/2*D*(1+Real.exp _) ≤ _ at rhs
  have m := mul_le_mul dd (add_le_add_right ec 1) (by positivity) dp.le
  linarith only [rhs,check,uu,m]

private theorem gauss5 :
    1-epsilon 5 ≤ ∫ z : ℝ, (Real.cosh z)⁻¹^2 ∂gaussianReal 0 (281/1000) := by
  apply gauss_numbers _ (by norm_num) (83056/100000) (72563/100000) (134436/100000)
  all_goals first | norm_num [epsilon,p]
  have h := Real.exp_bound' (x := 1405/4748) (by norm_num) (by norm_num) (n := 8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem gauss6 :
    1-epsilon 6 ≤ ∫ z : ℝ, (Real.cosh z)⁻¹^2 ∂gaussianReal 0 (49/400) := by
  apply gauss_numbers _ (by norm_num) (91439/100000) (84758/100000) (119245/100000)
  all_goals first | norm_num [epsilon,p]
  have h := Real.exp_bound' (x := 245/1392) (by norm_num) (by norm_num) (n := 8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem five_six_output_moments {k : ℕ} (small : k=5 ∨ k=6) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) (h : ℕ) (hh : 1 ≤ h) :
    moment (update k (by omega) t.toNNReal x) h ≤ b k h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  let μ := (fields k (by omega) t.toNNReal x : Measure (Factor × Factor))
  have v := (five_six_field_scales small ht hx).2
  have spread : (∫ ab, fieldSpread ab.1 ab.2 ∂μ) ≤ epsilon k := by
    rcases small with rfl|rfl
    · have cap : (countRate 5 t.toNNReal:ℝ)*(∫ u, (logCost u)^2 ∂(productLaw (5-1) (by decide) x : Measure Message)) ≤
          2*((281/1000:ℝ≥0):ℝ) := by norm_num at v ⊢; exact v
      have cmp := gauss5.trans (Fourier.gaussian_spread_lower 5 (by decide) t.toNNReal x hx.2.2.1 _ cap)
      change _ ≤ 1-∫ ab, fieldSpread ab.1 ab.2 ∂μ at cmp
      linarith only [cmp]
    · have cap : (countRate 6 t.toNNReal:ℝ)*(∫ u, (logCost u)^2 ∂(productLaw (6-1) (by decide) x : Measure Message)) ≤
          2*((49/400:ℝ≥0):ℝ) := by norm_num at v ⊢; exact v
      have cmp := gauss6.trans (Fourier.gaussian_spread_lower 6 (by decide) t.toNNReal x hx.2.2.1 _ cap)
      change _ ≤ 1-∫ ab, fieldSpread ab.1 ab.2 ∂μ at cmp
      linarith only [cmp]
  have c : (1/2:ℝ)^(n+1) ≤ 1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.succ_pos n)
  have eqn := update_moment_spread k (by omega) t.toNNReal x n
  change _ ≤ (1/2:ℝ)^(n+1)+(1/2-(1/2:ℝ)^(n+1))*∫ ab, fieldSpread ab.1 ab.2 ∂μ at eqn
  exact eqn.trans ((add_le_add_right (mul_le_mul_of_nonneg_left spread (sub_nonneg.mpr c)) _).trans_eq
    (by simp only [b,Nat.succ_eq_add_one]; ring))

end SurveyPropagation.Common

