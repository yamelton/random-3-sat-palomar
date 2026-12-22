module
public import ThreeSat.Propagation.Vector
import all ThreeSat.Propagation.Vector
@[expose] public section


/-! A one-jump certificate. Every column approximates testing at the
current point multiplied by one independent mark. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Propagation

open ThreeSat.Tree ThreeSat.Quadrature


abbrev Operator := (ℝ → ℝ) → ℝ → ℝ

namespace Plan

variable (A : Plan)

noncomputable def rate := (A.numerator:ℝ)/A.denominator
noncomputable def column (i : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ range A.grid.size, (A.coeff i j:ℝ)*f (A.grid.x j)

structure Models (T : Operator) : Prop where
  good : A.grid.Good
  pos : 0 < A.scale
  dpos : 0 < A.denominator
  rpos : 0 ≤ A.rate
  rle : A.rate ≤ 7
  stable : ∀ {f M}, Test f M → Test (T f) M
  error : ∀ i < A.grid.size, ∀ {f M}, Test f M →
    |(A.scale:ℝ)*T f (A.grid.x i) - A.column i f| ≤ (A.miss i:ℝ)*M

theorem product_eq (v : Vec) (f : ℝ → ℝ) :
    ∑ i ∈ range A.grid.size, (read v i:ℝ)*A.column i f =
    ∑ j ∈ range A.grid.size, (A.product v j:ℝ)*f (A.grid.x j) := by
  simp only [product,total_eq,Int.cast_sum,Int.cast_mul,column,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

variable {A} {T : Operator} {f : ℝ → ℝ} {M : ℝ}

theorem Models.transport (h : A.Models T) (v : Vec) (hf : Test f M) :
    |(A.scale:ℝ)*A.grid.dot v (T f) -
      ∑ j ∈ range A.grid.size, (A.product v j:ℝ)*f (A.grid.x j)| ≤
        (A.residual v:ℝ)*M := by
  rw [← product_eq,Grid.dot,mul_sum,← sum_sub_distrib,residual,total_eq,Int.cast_sum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  have hh := mul_le_mul_of_nonneg_left (h.error i (mem_range.mp hi) hf)
    (abs_nonneg (read v i:ℝ))
  rw [← abs_mul] at hh
  simp only [magnitude_eq,Int.cast_mul,Int.cast_abs]
  rw [mul_assoc |(read v i:ℝ)| _ M]
  convert hh using 2
  ring

theorem Models.rounding (h : A.Models T) (v : Vec) (n : ℕ) (hf : Test f M) :
    |A.rate/(n+1:ℝ)/A.scale * (∑ j ∈ range A.grid.size, (A.product v j:ℝ)*f (A.grid.x j))
      - A.grid.dot (A.next v n) f| ≤ (A.grid.size:ℝ)*M := by
  rw [Grid.dot,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g:=fun _ => M) ?_).trans (by simp)
  intro j hj
  have he := ediv_bound (A.product v j * A.numerator) (A.multiple n)
    (mul_pos (mul_pos h.pos h.dpos) (by positivity))
  rw [next,read_build _ _ (mem_range.mp hj),← mul_assoc,← sub_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · simp only [multiple,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one] at he ⊢
    convert he using 3
    simp only [rate,div_eq_mul_inv,mul_inv]; ring
  exact hf.bound (Ioc_subset_Icc_self (h.good.2.2.2 j (mem_range.mp hj)))

end Plan

end ThreeSat.Propagation
