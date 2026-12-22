module
public import Joint.StencilBasis
import all Joint.StencilBasis
@[expose] public section


/-! Pair the reflected grid points before bounding the absolute
coefficient sum. For the omitted root only a linear factor remains.
Each intact pair contributes one quadratic factor with no linear term. -/
namespace K3Stencil
open ThreeSat.Stencil Finset Polynomial
noncomputable section

def mass (p : ℤ[X]) : ℤ := ∑ j ∈ range size, |p.coeff j|

theorem shift (p : ℤ[X]) : mass (X*p) ≤ mass p := by
  unfold mass
  rw [show size = 63+1 from rfl,sum_range_succ',sum_range_succ (fun j => |p.coeff j|)]
  simp only [coeff_X_mul, coeff_X_mul_zero,abs_zero,add_zero]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem sub_bound (p q : ℤ[X]) (z : ℤ) (h : mass q ≤ mass p) :
    mass (q - C z * p) ≤ (1 + |z|) * mass p := by
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add_right h (|z| * mass p))
  unfold mass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_sub,coeff_C_mul,← abs_mul]
  exact abs_sub _ _

def pair (i j : ℕ) := factor i j * factor i (63-j)

def price (i j : ℕ) : ℤ :=
  if i=j ∨ i=63-j then 1 + |point j| else 1 + (point j)^2

theorem price_nn (i j : ℕ) : 0 ≤ price i j := by
  unfold price
  split <;> positivity

theorem pair_bound (p : ℤ[X]) (i j : ℕ) (hj : j < 32) :
    mass (pair i j * p) ≤ price i j * mass p := by
  have he : point (63-j) = -point j := by unfold point; omega
  by_cases a : i = j
  · have b : i ≠ 63-j := by omega
    rw [pair,factor,factor,if_pos a,if_neg b,one_mul,sub_mul,price,if_pos (Or.inl a)]
    simpa only [he,abs_neg] using sub_bound p (X*p) (point (63-j)) (shift p)
  by_cases b : i = 63-j
  · rw [pair,factor,factor,if_neg a,if_pos b,mul_one,sub_mul,price,if_pos (Or.inr b)]
    exact sub_bound p (X*p) (point j) (shift p)
  have heq : pair i j = X^2 - C ((point j)^2) := by
    rw [pair,factor,factor,if_neg a,if_neg b,he,map_neg,C_pow]
    ring
  have h : mass (X^2 * p) ≤ mass p := by
    rw [sq,mul_assoc]
    exact (shift _).trans (shift _)
  rw [heq,sub_mul,price,if_neg (not_or.mpr ⟨a,b⟩)]
  have hs := sub_bound p (X^2*p) ((point j)^2) h
  rw [abs_of_nonneg (by positivity : 0 ≤ (point j)^2)] at hs
  exact hs

theorem paired (i : ℕ) : basis i = (∏ j ∈ range 32, pair i j) * C (leading i) := by
  rw [basis,mul_comm,show size = 32+32 from rfl,prod_range_add,
    show (∏ j ∈ range 32, pair i j) = _ from prod_mul_distrib]
  congr 2
  rw [← prod_range_reflect (fun j => factor i (32+j)) 32]
  exact prod_congr rfl fun j hj => by
    rw [show 32+(32-1-j) = 63-j by have := mem_range.mp hj; omega]

end
end K3Stencil
