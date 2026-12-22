module
public import ThreeSat.Thin.Convolution
import all ThreeSat.Thin.Convolution
@[expose] public section


/-! A weighted Cauchy inequality for the two binomial kernels. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


abbrev Vec := ℕ → ℝ

theorem bipartite {N M : ℕ} (u v : Vec) {w : Array2} {a b : Vec}
    (hw : ∀ i j, 0 ≤ w i j)
    (ha : ∀ i < N, ∑ j ∈ range M, w i j ≤ a i)
    (hb : ∀ j < M, ∑ i ∈ range N, w i j ≤ b j) :
    ∑ i ∈ range N, ∑ j ∈ range M, w i j * u i * v j ≤
      √(∑ i ∈ range N, a i * u i ^ 2) * √(∑ j ∈ range M, b j * v j ^ 2) := by
  let s := range N ×ˢ range M
  have he := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun z => √(w z.1 z.2) * u z.1) (fun z => √(w z.1 z.2) * v z.2)
  have he' (i j : ℕ) :
      √(w i j) * u i * (√(w i j) * v j) = w i j * u i * v j := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw _ _),mul_assoc]
  simp only [s,Finset.sum_product,he',mul_pow,Real.sq_sqrt (hw _ _)] at he
  refine he.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha i (mem_range.mp hi)) (sq_nonneg _)
  · rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb j (mem_range.mp hj)) (sq_nonneg _)

def size (N : ℕ) (u : Vec) := √(∑ i ∈ range N, u i ^ 2)
def side (N : ℕ) (u : Array2) (l : ℕ) := √(∑ i ∈ range N, weight i * u i l ^ 2)

theorem side_nn (N : ℕ) (u : Array2) (l : ℕ) : 0 ≤ side N u l := Real.sqrt_nonneg _
theorem size_nn (N : ℕ) (u : Vec) : 0 ≤ size N u := Real.sqrt_nonneg _

theorem size_sq (N : ℕ) (u : Vec) : size N u ^ 2 = ∑ i ∈ range N, u i ^ 2 :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))

theorem side_sq (N : ℕ) (u : Array2) (l : ℕ) :
    side N u l ^ 2 = ∑ i ∈ range N, weight i * u i l ^ 2 :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => mul_nonneg (weight_pos _).le (sq_nonneg _)))

theorem side_bound {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (N : ℕ) (u v : Array2) (l k : ℕ) :
    ∑ i ∈ range N, weight i * u i l * ∑ j ∈ range N, C p i j * v j k ≤
      side N u l * (√p * side N v k) := by
  let w (i j : ℕ) := weight i * C p i j
  have hw (i j : ℕ) : 0 ≤ w i j := mul_nonneg (weight_pos _).le (B_nn hp _ _)
  have ha (i : ℕ) (hi : i < N) : ∑ j ∈ range N, w i j ≤ weight i := by
    unfold w
    rw [← mul_sum]
    exact mul_le_of_le_one_right (weight_pos _).le (C_sum hp hi)
  have hb (j : ℕ) (_ : j < N) : ∑ i ∈ range N, w i j ≤ p * weight j :=
    sum_le_hasSum _ (fun i _ => hw i j) (C_column hp j)
  refine le_trans ?_ ((bipartite (fun i => u i l) (fun j => v j k) hw ha hb).trans_eq ?_)
  · simp only [mul_sum,w,mul_assoc,mul_left_comm,mul_comm,le_refl]
  · simp only [side,mul_assoc,← mul_sum,Real.sqrt_mul hp.1]

theorem pre_bound {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) (L : ℕ) (u v : Vec) :
    ∑ l ∈ range L, u l * ∑ k ∈ range L, B p l k * v k ≤
      size L u * size L v * √p⁻¹ := by
  have hw := B_nn (Ioc_subset_Icc_self hp)
  have ha (l : ℕ) (hl : l < L) : ∑ k ∈ range L, B p l k ≤ 1 := by
    simpa [B_sum] using (truncate p hl (fun _ => 1)).le
  have hb (k : ℕ) (_ : k < L) : ∑ l ∈ range L, B p l k ≤ p⁻¹ :=
    sum_le_hasSum _ (fun i _ => hw i k) (B_column hp k)
  refine le_trans ?_ ((bipartite u v hw ha hb).trans_eq ?_)
  · simp only [mul_sum,mul_left_comm,mul_comm,le_refl]
  · simp only [size,one_mul,← mul_sum,Real.sqrt_mul (inv_nonneg.mpr hp.1.le)]
    ring

end ThreeSat.Thin
