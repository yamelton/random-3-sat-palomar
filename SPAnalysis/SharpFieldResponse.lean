module
public import SPAnalysis.SecondResponse
import all SPAnalysis.SecondResponse
public import SPAnalysis.FieldResponse
import all SPAnalysis.FieldResponse
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators

namespace SurveyPropagation.Response

def gap (u v : Law) (h : ℕ) : ℝ := |moment v h-moment u h|
def gapAfter (u v : Law) (H : ℕ) : ℝ := ∑' i, gap u v (i+H)

theorem gap_summable (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) (H : ℕ) :
    Summable (fun i => gap u v (i+H)) := (summable_nat_add_iff (f := gap u v) H).mpr
      (((hasSum_moments v hv).summable.sub (hasSum_moments u hu).summable).abs)

private theorem fixed_two (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) (z : Pair) (r : ℕ) :
    |(∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))| ≤
      (r:ℝ)*(gap u v 1+2*gap u v 2)*(z.1:ℝ)+((r:ℝ)/4*gap u v 2+2*gapAfter u v 3) := by
  obtain ⟨q,s,w,B,q0,q1,s0,s1,w0,wa,sum,cap,first,ev,series⟩ := field_expansion u v hu hv z r
  let d (h : ℕ) := moment v h-moment u h
  have sB : Summable (fun h => B h*d h) := series.summable
  have st := (summable_nat_add_iff 3).mpr sB
  have split := sB.sum_add_tsum_nat_add 3
  have val := series.tsum_eq
  have d0 : d 0=0 := by simp [d,moment]
  rw [←val]
  change |∑' h, B h*d h| ≤ _
  rw [←split,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [d0,mul_zero,zero_add]
  have one : |B 1| ≤ (r:ℝ)*(z.1:ℝ) := by
    rw [first,abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q0 _)) w0) (sub_nonneg.mpr q1.le))]
    calc
      _ ≤ (r:ℝ)*q^(r-1)*w := mul_le_of_le_one_right (by positivity) (sub_le_self _ q0)
      _ ≤ (r:ℝ)*1*(z.1:ℝ) := by gcongr; exact pow_le_one₀ q0 q1.le
      _ = _ := by ring
  have two := (insertion_two q0 q1 s0 s1 w0 sum cap first ev).trans
    (show (r:ℝ)*(1/4+2*w) ≤ (r:ℝ)*(1/4+2*(z.1:ℝ)) by gcongr)
  have bd1 := mul_le_mul_of_nonneg_right one (abs_nonneg (d 1))
  have bd2 := mul_le_mul_of_nonneg_right two (abs_nonneg (d 2))
  have bdT : |∑' i, B (i+3)*d (i+3)| ≤ 2*gapAfter u v 3 := by
    have n := norm_tsum_le_tsum_norm (f := fun i : ℕ => B (i+3)*d (i+3)) (by simpa only [Real.norm_eq_abs] using st.abs)
    simp only [Real.norm_eq_abs] at n
    have h := st.abs.tsum_le_tsum (g := fun i : ℕ => 2*gap u v (i+3)) (fun i => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (cap _) (abs_nonneg _)) ((gap_summable u v hu hv 3).mul_left _)
    rw [tsum_mul_left] at h
    exact n.trans h
  apply (abs_add_le _ _).trans
  apply ((add_le_add_right (abs_add_le _ _) _).trans)
  rw [abs_mul,abs_mul]
  change _ ≤ (r:ℝ)*(|d 1|+2*|d 2|)*(z.1:ℝ)+((r:ℝ)/4*|d 2|+2*gapAfter u v 3)
  linarith only [bd1,bd2,bdT]

theorem sharp_output (ρ : ℝ≥0) (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    {Z : ℝ} (hz : ∀ s : Icc (0:ℝ) 1, Real.exp (-(ρ:ℝ)*moment (mixedWarnings u v s) 1) ≤ Z) (r : ℕ) :
    |mean (pairLaw ρ v) (rootTest r)-mean (pairLaw ρ u) (rootTest r)| ≤
      (ρ:ℝ)*((r:ℝ)*Z*gap u v 1+(r:ℝ)*(1/4+2*Z)*gap u v 2+2*gapAfter u v 3) := by
  have bd := lift_response_bound ρ u v r ((r:ℝ)*(gap u v 1+2*gap u v 2)) _ Z
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))))
    (fun z => fixed_two u v hu hv z r) hz
  exact bd.trans_eq (by ring)

end SurveyPropagation.Response
