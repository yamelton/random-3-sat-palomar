module
public import ThreeSat.Thin.Gram
import all ThreeSat.Thin.Gram
@[expose] public section


/-! Applying the Gram estimate to the actual cost of a refinement. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
variable {E : Experiment} {P : Process} {L N : ℕ}

def spent (E : Experiment) (N k : ℕ) := ∑ i ∈ range N, E.bill (i,k)
def demand (E : Experiment) (N : ℕ) := side N E.warning.deficit

theorem spent_nn (E : Experiment) (N k : ℕ) : 0 ≤ spent E N k :=
  sum_nonneg fun _ _ => E.bill_nn _

theorem spent_le (h : E.Calibrated) (N L : ℕ) :
    ∑ k ∈ range L, spent E N k ≤ E.cost := by
  have he := sum_le_hasSum (range N ×ˢ range L) (fun z _ => E.bill_nn z) (Experiment.bill_sum h)
  rw [sum_product,sum_comm] at he
  exact he

theorem need_le (h : E.Calibrated) (N k : ℕ) :
    demand E N k ^ 2 ≤ 4 * E.b (k+1) * spent E N k := by
  rw [demand,side_sq,spent,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Experiment.bill,mul_left_comm (4 * _)]
  exact mul_le_mul_of_nonneg_left (Experiment.true_price h i k) (weight_pos _).le

theorem demand_sq (h : E.Calibrated) (N L : ℕ) :
    size L (demand E N)^2 ≤ 4*E.cost := by
  rw [size_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (spent_le h N L) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun k _ => (need_le h N k).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    ((h k) ▸ (E.c_range 1 k).2)) (spent_nn E _ _)

theorem weighted (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (N L : ℕ) (u : Vec) :
    dot L u (action P L (demand E N)) ^ 2 ≤ energy P L u * (4*E.cost) := by
  let f (k : ℕ) := √(moment P.data.ν (k+1) * adj P L u k ^ 2)
  let d (k : ℕ) := √(4*spent E N k)
  have he (k : ℕ) : |adj P L u k * demand E N k| ≤ f k * d k := by
    have hh := need_le h N k
    rw [Experiment.b,hp] at hh
    unfold f d
    rw [← Real.sqrt_mul (mul_nonneg (moment_nonneg _ _) (sq_nonneg _)),← Real.sqrt_sq_eq_abs,
      Real.sqrt_le_sqrt_iff (mul_nonneg
        (mul_nonneg (moment_nonneg _ _) (sq_nonneg _))
        (mul_nonneg (by norm_num) (spent_nn _ _ _))),mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (adj P L u k))]
  have hh : |dot L u (action P L (demand E N))| ≤ ∑ j ∈ range L, f j * d j := by
    rw [dot_adj,dot]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => he _)
  have hf : ∑ j ∈ range L, f j ^ 2 = energy P L u :=
    sum_congr rfl fun _ _ => Real.sq_sqrt (mul_nonneg (moment_nonneg _ _) (sq_nonneg _))
  have hd : ∑ j ∈ range L, d j ^ 2 ≤ 4 * E.cost := by
    simp only [d,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (spent_nn _ _ _)),← mul_sum]
    exact mul_le_mul_of_nonneg_left (spent_le h _ _) (by norm_num)
  rw [← sq_abs,← hf]
  exact ((pow_le_pow_left₀ (abs_nonneg _) hh _).trans
    (sum_mul_sq_le_sq_mul_sq _ f d)).trans
      (mul_le_mul_of_nonneg_left hd (sum_nonneg fun _ _ => sq_nonneg _))

theorem cost_nn (E : Experiment) : 0 ≤ E.cost := tsum_nonneg E.bill_nn

theorem action_sq [P.data.Bounds] (h : E.Calibrated) (hp : E.prior = P.data.ν) (N L : ℕ) :
    β * size L (action P L (demand E N))^2 ≤ q * (4*E.cost) := by
  let u := action P L (demand E N)
  have hu : ∀ i < L, 0 ≤ u i := fun i _ => action_nn (fun j _ => side_nn _ _ j) i
  have he : dot L u u ^ 2 ≤ energy P L u * (4*E.cost) := weighted h hp N L u
  rw [dot_self] at he
  have hb := mul_le_mul_of_nonneg_right (contract P hu) (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 4) (cost_nn E))
  change β * size L u ^ 2 ≤ _
  rcases (sq_nonneg (size L u)).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact mul_nonneg q_pos.le (mul_nonneg (by norm_num) (cost_nn E))
  apply le_of_mul_le_mul_right _ hz
  linarith only [mul_le_mul_of_nonneg_left he β_pos.le,hb]

end ThreeSat.Thin
