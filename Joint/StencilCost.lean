module
public import Joint.StencilBound
import all Joint.StencilBound
@[expose] public section


/-! The remaining check is a scalar sum of 64 products of 32 integer
factors. The certificate uses the exact integer leading coefficients. -/
namespace K3Stencil
open ThreeSat.Stencil Finset Polynomial
noncomputable section

def bound (i : ℕ) : ℕ → ℤ
  | 0 => |leading i|
  | n+1 => price i n * bound i n

def total : ℕ → ℤ
  | 0 => 0
  | n+1 => total n + bound n 32

theorem product_bound (i : ℕ) (n : ℕ) (hn : n ≤ 32) :
    mass ((∏ j ∈ range n, pair i j) * C (leading i)) ≤ bound i n := by
  induction n with
  | zero =>
    rw [prod_range_zero,one_mul,bound,mass,sum_eq_single_of_mem 0 (mem_range.mpr (by decide))]
    · rw [coeff_C_zero]
    intro b _ hb
    rw [coeff_C,if_neg hb,abs_zero]
  | succ n ih =>
    rw [prod_range_succ,mul_comm _ (pair i n),mul_assoc,bound]
    exact (pair_bound _ _ _ hn).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (price_nn _ _))

theorem sum_bound (n : ℕ) : (∑ i ∈ range n, mass (basis i)) ≤ total n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ,total,paired]
    exact add_le_add ih (product_bound _ _ le_rfl)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem numeric : total 64 ≤ 6 * common := by decide +kernel

theorem cost : (∑ i ∈ range size, ∑ j ∈ range size, |entry i j|) ≤ 6 * common := by
  refine le_trans (le_of_eq ?_) ((sum_bound size).trans numeric)
  refine sum_congr rfl fun i hi => ?_
  unfold mass
  simp only [coefficient (mem_range.mp hi)]

theorem passed_cost : decide ((∑ i ∈ range size, ∑ j ∈ range size, |entry i j|) ≤ 6*common) =
    true := decide_eq_true cost

end
end K3Stencil
