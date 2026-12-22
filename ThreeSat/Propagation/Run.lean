module
public import ThreeSat.Propagation.Step
import all ThreeSat.Propagation.Step
@[expose] public section


/-! A finite calculation with integer states. The sum is over the
first n terms of the exponential series, starting with the empty field. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Propagation

open ThreeSat.Tree ThreeSat.Quadrature


namespace Plan
variable {A : Plan} {T : Operator}

theorem run_step (h : A.Models T) (n : ℕ) :
    A.Approx T n (A.run n).current (A.run n).error := by
  induction n with
  | zero => exact initial h
  | succ n ih => exact next_approx h ih

theorem run_sum (h : A.Models T) {f : ℝ → ℝ} {M : ℝ} (hm : 0 < M) (hf : Test f M) (n : ℕ) :
    |(∑ k ∈ range n, A.power T f k) - A.grid.dot (A.run n).acc f| ≤ ((A.run n).budget:ℝ)*M := by
  induction n with
  | zero => simp [run,Grid.dot_zero]
  | succ n ih =>
    rw [sum_range_succ,run]
    dsimp only
    rw [Grid.dot_add,Int.cast_add,add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ih (run_step h n hm hf))

theorem iterate_test (h : A.Models T) {f : ℝ → ℝ} {M : ℝ} (hf : Test f M) (n : ℕ) :
    Test (T^[n] f) M := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.stable ih

theorem power_bound (h : A.Models T) {f : ℝ → ℝ} {M : ℝ} (hf : Test f M) (n : ℕ) :
    |A.power T f n| ≤ (A.scale:ℝ)*((7:ℝ)^n/n.factorial)*M := by
  have hs : (0:ℝ) < A.scale := by exact_mod_cast h.pos
  have hr := h.rpos
  rw [power,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (A.scale:ℝ)*(A.rate^n/n.factorial))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hr h.rle _) (by positivity)) hs.le)
    ((iterate_test h hf n).bound ⟨zero_le_one,le_rfl⟩) (abs_nonneg _) (by positivity)

theorem tail_coef {n : ℕ} (hn : 14 ≤ n) (i : ℕ) :
    (7:ℝ)^(i+n) / (i+n).factorial ≤ 7^n/n.factorial * (1/2)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ _ i,← mul_assoc,Nat.succ_add,pow_succ,Nat.factorial_succ]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    have hh : (14:ℝ) ≤ n := by exact_mod_cast hn
    field_simp
    linarith

end Plan
end ThreeSat.Propagation

