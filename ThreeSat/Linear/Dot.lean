module
public import SatLinear
import all SatLinear
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs
@[expose] public section


/-! Every contraction reduces to an exact sum. Even if a
partial sum wraps, only the magnitude of the final result matters. -/
open Finset

namespace ThreeSat.Linear


theorem get_map {α β} (a : Array α) (f : α → β) (i : ℕ) (u : α) (v : β) (h : f u = v) :
    (a.map f).getD i v = f (a.getD i u) := by
  by_cases hi : i < a.size
  · simp [Array.getD,hi]
  · simp [Array.getD,hi,h]

theorem val_tab {n : ℕ} (f : ℕ → ℤ) {i : ℕ} (hi : i < n) :
    val (tab n f) i = f i := by
  simp [val,tab,Array.getD,hi]

theorem sum_stats (a : Big) (n : ℕ) : (stats a n).1 = ∑ i ∈ range n, |val a i| := by
  induction n with
  | zero => simp [stats]
  | succ n ih => simp only [stats,ih,sum_range_succ,abs_eq_max_neg]

theorem max_stats (a : Big) {n : ℕ} {i : ℕ} (hi : i < n) :
    |val a i| ≤ (stats a n).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stats,abs_eq_max_neg]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i; exact le_max_right _ _
    rw [← abs_eq_max_neg]
    exact (ih h).trans (le_max_left _ _)

def prod (n : ℕ) (a b : Big) := ∑ i ∈ range n, val a i*val b i

theorem prod_bound (n : ℕ) (a b : Big) :
    |prod n a b| ≤ (stats a n).1*(stats b n).2 := by
  rw [sum_stats,sum_mul,prod]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (max_stats _ (mem_range.mp hi)) (abs_nonneg _)

theorem big_loop (a b : Big) (n : ℕ) (s : ℤ) :
    dotBigLoop a b n s = s + prod n a b := by
  unfold prod
  induction n generalizing s with
  | zero => simp [dotBigLoop]
  | succ n ih => rw [dotBigLoop,ih,sum_range_succ]; unfold val; ring

theorem fast_loop (a b : Big) (n : ℕ) (s : Int64) :
    dotLoop (a.map Int64.ofInt) (b.map Int64.ofInt) n s =
      s + Int64.ofInt (prod n a b) := by
  unfold prod
  induction n generalizing s with
  | zero => simp only [dotLoop,range_zero,sum_empty]; change s = s+0; simp
  | succ n ih =>
    rw [dotLoop,ih,get_map a _ n 0 0 rfl,get_map b _ n 0 0 rfl,sum_range_succ,
      Int64.ofInt_add,Int64.ofInt_mul]
    unfold val
    rw [Int64.add_assoc,Int64.add_comm (_ * _)]

theorem dot_eq {n : ℕ} (a b : Pack n) :
    dot a b = ∑ i ∈ range n, val a.data i * val b.data i := by
  unfold dot
  split
  next h =>
    rw [dotFast,a.word,b.word,fast_loop,Int64.zero_add]
    apply Int64.toInt_ofInt_of_le
    all_goals
      rw [a.bounds,b.bounds] at h
      have hw : |prod n a.data b.data| < 2^63 := by
        refine lt_of_le_of_lt (le_min (prod_bound n _ _) ?_) h
        rw [show prod n a.data b.data = prod n b.data a.data by
          unfold prod; exact sum_congr rfl fun _ _ => mul_comm _ _]
        exact prod_bound n _ _
      rw [abs_lt] at hw
      omega
  rw [dotBig,big_loop,zero_add]; rfl

end ThreeSat.Linear
