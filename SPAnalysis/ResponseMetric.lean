module
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace SurveyPropagation.Response

/-- The two consecutive orders make the majorant telescope. -/
def orderScale (j : ℕ) : ℝ := ((j:ℝ)+1)*((j:ℝ)+2)
def weight (j : ℕ) : ℝ := 1/(orderScale j)^2
def tower (j : ℕ) : ℝ := 1/((j:ℝ)+2)^2

theorem tower_sum : Summable tower ∧ (∑' j, tower j) ≤ 1 := by
  have positive (j : ℕ) : 0 ≤ tower j := by unfold tower; positivity
  have upper (j : ℕ) : tower j ≤ 1/((j:ℝ)+1)-1/((j:ℝ)+2) := by
    unfold tower
    have a : 0 < (j:ℝ)+1 := by positivity
    have b : 0 < (j:ℝ)+2 := by positivity
    field_simp
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  have sum (n : ℕ) : (∑ j ∈ Finset.range n, tower j) ≤ 1-1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
      linarith only [ih,upper n]
  have cap (n : ℕ) : (∑ j ∈ Finset.range n, tower j) ≤ 1 := (sum n).trans (sub_le_self _ (by positivity))
  exact ⟨summable_of_sum_range_le positive cap,Real.tsum_le_of_sum_range_le positive cap⟩

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight orderScale; positivity

theorem weight_summable : Summable weight := by
  apply Summable.of_nonneg_of_le (fun j => (weight_pos j).le) _ tower_sum.1
  intro j
  unfold tower weight orderScale
  apply one_div_le_one_div_of_le (by positivity)
  have h : (j:ℝ)+2 ≤ ((j:ℝ)+1)*((j:ℝ)+2) := by nlinarith only [sq_nonneg (j:ℝ),Nat.cast_nonneg (α := ℝ) j]
  gcongr

private theorem unit (x : Law) (h : ℕ) : moment x h ≤ 1 := by
  simpa only [moment,integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono (integrable_monomial x h) (integrable_const (μ := (x : Measure Message)) (1:ℝ))
      (fun p => pow_le_one₀ p.2.1 p.2.2.le)

private theorem dist_terms (x y : Law) :
    Summable (fun j => weight j*(moment x (j+1)-moment y (j+1))^2) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_pos j).le (sq_nonneg _)) _ weight_summable
  intro j
  have a := moment_nonneg x (j+1); have b := moment_nonneg y (j+1)
  have c := unit x (j+1); have d := unit y (j+1)
  apply mul_le_of_le_one_right (weight_pos j).le
  exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩)

theorem coordinate (x y : Law) (j : ℕ) :
    |moment x (j+1)-moment y (j+1)| ≤ orderScale j * momentDistance weight x y := by
  have h := (dist_terms x y).le_tsum j (fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _))
  have sc : 0 < orderScale j := by unfold orderScale; positivity
  have dn : 0 ≤ squaredDistance weight x y := tsum_nonneg fun i => mul_nonneg (weight_pos i).le (sq_nonneg _)
  have hsq : (momentDistance weight x y)^2=squaredDistance weight x y := Real.sq_sqrt dn
  change 1/(orderScale j)^2*(moment x (j+1)-moment y (j+1))^2 ≤ squaredDistance weight x y at h
  rw [one_div,←div_eq_inv_mul] at h
  have h' := (div_le_iff₀ (sq_pos_of_pos sc)).1 h
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg sc.le (Real.sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt dn,mul_comm]; exact h'

/-- A linear-in-order bound controls the entire squared moment distance. -/
theorem sum_output (x y : Law) {C : ℝ} (c0 : 0 ≤ C)
    (bound : ∀ r : ℕ, 0 < r → |moment x r-moment y r| ≤ (r:ℝ)*C) :
    squaredDistance weight x y ≤ C^2 := by
  have row (j : ℕ) : weight j*(moment x (j+1)-moment y (j+1))^2 ≤ tower j*C^2 := by
    have b := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ((j+1:ℕ):ℝ)*C)).mpr (bound (j+1) (by omega))
    rw [sq_abs] at b
    calc
      _ ≤ weight j*(((j+1:ℕ):ℝ)*C)^2 := mul_le_mul_of_nonneg_left b (weight_pos j).le
      _ = _ := by unfold weight tower orderScale; push_cast; field_simp <;> ring
  have h := (dist_terms x y).tsum_le_tsum row (tower_sum.1.mul_right (C^2))
  rw [tsum_mul_right] at h
  exact h.trans (mul_le_of_le_one_left (sq_nonneg C) tower_sum.2)

end SurveyPropagation.Response
