module
public import SPAnalysis.ModeGenerating
import all SPAnalysis.ModeGenerating
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section


noncomputable section
open Complex Finset
open scoped BigOperators

namespace SurveyPropagation.Fourier

private theorem atom_series (D x : ℂ) (h : ‖D*x‖<1) (j : ℕ) :
    HasSum (fun n : ℕ => (n.choose j:ℂ)*D^(n-j)*x^(n+1)) ((x/(1-D*x))^(j+1)) := by
  apply (hasSum_nat_add_iff' j).mp
  have zero : (∑ n ∈ range j, (n.choose j:ℂ)*D^(n-j)*x^(n+1)) = 0 := by
    apply sum_eq_zero; intro n hn; simp [Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [zero,sub_zero]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one j h).mul_left (x^(j+1)) using 1
  · funext n; rw [Nat.add_sub_cancel, Nat.add_assoc, pow_add x n (j+1),mul_pow]
    ring
  · rw [div_pow]; ring

/-- Coefficient of x^{n+1} in (A+B x/(1-D x))^m. -/
def rationalCoeff (A B D : ℂ) (m n : ℕ) : ℂ :=
  ∑ j ∈ range m, (m.choose (j+1):ℂ)*A^(m-(j+1))*B^(j+1)*(n.choose j:ℂ)*D^(n-j)

theorem rational_series (A B D x : ℂ) (m : ℕ) (h : ‖D*x‖<1) :
    HasSum (fun n => rationalCoeff A B D m n*x^(n+1)) ((A+B*x/(1-D*x))^m-A^m) := by
  let W (j : ℕ) := (m.choose (j+1):ℂ)*A^(m-(j+1))*B^(j+1)
  have sums := hasSum_sum (s:=range m) (fun j _ => (atom_series D x h j).mul_left (W j))
  convert sums using 1
  · funext n; rw [rationalCoeff,sum_mul]; apply sum_congr rfl; intro j _; unfold W; ring
  · rw [add_comm A,add_pow, sum_range_succ']
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    rw [add_sub_cancel_right]
    apply sum_congr rfl; intro j _
    dsimp [W]; rw [div_pow,div_pow,mul_pow]; ring

private theorem nat_exchange (r n j : ℕ) :
    (n+1)*(r+1).choose (j+1)*n.choose j=(r+1)*(n+1).choose (j+1)*r.choose j := by
  calc
    _ = ((n+1)*n.choose j)*(r+1).choose (j+1) := by ring
    _ = ((n+1).choose (j+1)*(j+1))*(r+1).choose (j+1) := by rw [Nat.add_one_mul_choose_eq]
    _ = ((r+1).choose (j+1)*(j+1))*(n+1).choose (j+1) := by ring
    _ = _ := by rw [←Nat.add_one_mul_choose_eq,Nat.succ_eq_add_one]; ring

private theorem extend_coeff (A B D : ℂ) (m n M : ℕ) (h : m≤M) :
    rationalCoeff A B D m n =
    ∑ j ∈ range M, (m.choose (j+1):ℂ)*A^(m-(j+1))*B^(j+1)*(n.choose j:ℂ)*D^(n-j) := by
  apply sum_subset (range_mono h)
  intro j _ hj
  have z : m<j+1 := by simp only [mem_range,not_lt] at hj; omega
  simp [Nat.choose_eq_zero_of_lt z]

/-- Reciprocity between a radial coefficient of order n+1 and the coefficient
of the inserted warning of order r+1. Both indices are arbitrary. -/
theorem rational_exchange (s : ℂ) (r n : ℕ) :
    (n+1:ℕ)*rationalCoeff s (s-1) 1 (r+1) n =
    (r+1:ℕ)*rationalCoeff 1 (s-1) s (n+1) r := by
  rw [extend_coeff _ _ _ _ _ _ (le_max_left (r+1) (n+1)),
      extend_coeff _ _ _ _ _ _ (le_max_right (r+1) (n+1)),mul_sum,mul_sum]
  apply sum_congr rfl; intro j _
  simp only [one_pow,mul_one,Nat.add_sub_add_right]
  have eqn : ((n+1:ℕ):ℂ)*((r+1).choose (j+1):ℂ)*(n.choose j:ℂ) =
      ((r+1:ℕ):ℂ)*((n+1).choose (j+1):ℂ)*(r.choose j:ℂ) := by exact_mod_cast nat_exchange r n j
  linear_combination s^(r-j)*(s-1)^(j+1)*eqn

end SurveyPropagation.Fourier
