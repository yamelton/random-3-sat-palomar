module
public import ThreeSat.Linear.Dot
import all ThreeSat.Linear.Dot
@[expose] public section


/-! Block decomposition of large entries. The bounds for selecting
the fast path in the inner loop do not affect the mathematical output. -/
open Finset

namespace ThreeSat.Linear


variable {n : ℕ} (d : ℤ)

theorem split_val (a : Big) (i : ℕ) :
    d*val (split n d a).hi.data i + val (split n d a).lo.data i = val a i := by
  change d*((a.map (· / d)).getD i 0) + (a.map (· % d)).getD i 0 = val a i
  rw [get_map a _ i 0 0 (by simp),get_map a _ i 0 0 (by simp)]
  exact Int.mul_ediv_add_emod _ _

theorem exactDot_eq (a b : Big) :
    exactDot d (split n d a) (split n d b) =
      ∑ i ∈ range n, val a i * val b i := by
  simp only [exactDot,dot_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← split_val (n:=n) d a i,← split_val (n:=n) d b i]
  ring

theorem oneDot_eq (a : Pack n) (b : Big) :
    oneDot d a (split n d b) =
      ∑ i ∈ range n, val a.data i * val b i := by
  simp only [oneDot,dot_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← split_val (n:=n) d b i]
  ring

theorem row_val (f : ℕ → ℤ) {i : ℕ} (hi : i < n) :
    val (row n f).data i = f i := val_tab f hi

theorem dot_row (f g : ℕ → ℤ) :
    dot (row n f) (row n g) = ∑ i ∈ range n, f i*g i := by
  rw [dot_eq]
  exact sum_congr rfl fun i hi => by rw [row_val _ (mem_range.mp hi),row_val _ (mem_range.mp hi)]

theorem exact_tab (f g : ℕ → ℤ) :
    exactDot d (split n d (tab n f)) (split n d (tab n g)) =
      ∑ i ∈ range n, f i * g i := by
  rw [exactDot_eq]
  exact sum_congr rfl fun i hi => by rw [val_tab _ (mem_range.mp hi),val_tab _ (mem_range.mp hi)]

end ThreeSat.Linear

