module
public import ThreeSat.Stability.Verified
import all ThreeSat.Stability.Verified
public import ThreeSat.Thin.Generating
import all ThreeSat.Thin.Generating
@[expose] public section


/-! Generating function bound for one iteration. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
variable {L : ℕ} {u : Vec} {M t : ℝ} {P : Process}

def adj (P : Process) (L : ℕ) (u : Vec) (j : ℕ) :=
  ∑ l ∈ range L, u l * entry P l j
def back (P : Process) (L : ℕ) (u : Vec) (j : ℕ) :=
  moment P.data.ν (j+1) * adj P L u j
def factor := β/q
def rev (P : Process) (L : ℕ) (u : Vec) (j : ℕ) := factor * back P L u j
def gram (P : Process) (L : ℕ) (u : Vec) := action P L (rev P L u)

theorem factor_pos : 0 < factor := div_pos β_pos q_pos
theorem adj_nn (hu : ∀ i < L, 0 ≤ u i) (j : ℕ) : 0 ≤ adj P L u j :=
  sum_nonneg fun _ hl => mul_nonneg (hu _ (mem_range.mp hl)) (entry_nn _ _ _)

theorem rev_nn (hu : ∀ i < L, 0 ≤ u i) (j : ℕ) : 0 ≤ rev P L u j :=
  mul_nonneg factor_pos.le (mul_nonneg (moment_nonneg _ _) (adj_nn hu _))

theorem gram_nn (hu : ∀ i < L, 0 ≤ u i) (j : ℕ) : 0 ≤ gram P L u j :=
  action_nn (fun _ _ => rev_nn hu _) _

theorem poly_mean (P : Process) (L : ℕ) (u : Vec) (t : ℝ) :
    Mean P.data.joint (evaluated L u t)
      (polynomial L (back P L (action P L u)) t) := by
  exact Mean.finite_sum (range L) fun j _ =>
    ((P.data.means_v (j+1)).prod (Mean.finite_sum (range L) fun l _ =>
      (Mean.finite_sum (range L) fun k _ =>
        (entry_mean P l k).mul (u k)).prod (entry_mean P l j))).mul (t^j)

theorem cone_step (P : Process) [P.data.Bounds] (hu : ∀ i < L, 0 ≤ u i) (hm : 0 ≤ M) (h : cone L u M) :
    cone L (rev P L (action P L u)) M := by
  intro t ht
  obtain ⟨hi,hj⟩ := P.data.J_bound ht
  have he := (poly_mean P L u t).mono ((Mean.of_int hi).scale M) (poly_point hu h ht)
  rw [show polynomial L (rev P L (action P L u)) t =
      factor * polynomial L (back P L (action P L u)) t by
    simp only [polynomial,mul_sum,rev,mul_assoc]]
  refine (mul_le_mul_of_nonneg_left he factor_pos.le).trans ?_
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ q_pos]
  linarith only [mul_le_mul_of_nonneg_left hj hm]


theorem column_le (P : Process) (L k : ℕ) : ∑ l ∈ range L, entry P l k ≤ 1 := by
  apply (Mean.finite_sum (range L) fun l _ => entry_mean P l k).mono (Mean.const _ 1)
  intro z
  rw [← mul_sum]
  have hw := sum_le_hasSum (range L) (fun l _ =>
    B_nn (Ioc_subset_Icc_self z.2) l k) (B_column z.2 k)
  exact (mul_le_mul_of_nonneg_left hw z.2.1.le).trans_eq (mul_inv_cancel₀ z.2.1.ne')

theorem action_bound (P : Process) (hu : ∀ i < L, 0 ≤ u i) (h : cone L u M) :
    size L (action P L u) ^ 2 ≤ (M * g 1)^2 := by
  have he : ∑ l ∈ range L, action P L u l ≤ M * g 1 := by
    refine le_trans ?_ (h 1 ⟨zero_le_one,le_refl _⟩)
    unfold action polynomial
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    rw [← sum_mul,one_pow,mul_one]
    exact mul_le_of_le_one_left (hu _ (mem_range.mp hk)) (column_le _ _ _)
  rw [size_sq]
  have hn : ∀ i ∈ range L, 0 ≤ action P L u i := fun i _ => action_nn hu i
  exact (sum_sq_le_sq_sum_of_nonneg hn).trans (pow_le_pow_left₀ (sum_nonneg hn) he _)

end ThreeSat.Thin
