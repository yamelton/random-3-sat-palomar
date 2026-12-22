module
public import SPAnalysis.CheckedOddSeries
import all SPAnalysis.CheckedOddSeries
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SPA.Trig

def cosineTerm (x : ℝ) (j : ℕ) := (-(x*x))^j/((2*j).factorial:ℝ)
def sineTerm (x : ℝ) (j : ℕ) := (-(x*x))^j*x/((2*j+1).factorial:ℝ)

theorem cosine_step (x : ℝ) (j : ℕ) :
    cosineTerm x (j+1) = cosineTerm x j * (-(x*x)) / (((2*j+1)*(2*j+2):ℕ):ℝ) := by
  simp only [cosineTerm,show 2*(j+1)=2*j+1+1 by omega,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

theorem sine_step (x : ℝ) (j : ℕ) :
    sineTerm x (j+1) = sineTerm x j * (-(x*x)) / (((2*j+2)*(2*j+3):ℕ):ℝ) := by
  rw [sineTerm,sineTerm,show 2*(j+1)+1=2*j+1+1+1 by omega,
    Nat.factorial_succ (2*j+1+1),Nat.factorial_succ (2*j+1),pow_succ]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem group_terms (x : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (2*n), ((x:ℂ)*Complex.I)^m/m.factorial) =
      ((∑ j ∈ Finset.range n,cosineTerm x j : ℝ):ℂ) +
        ((∑ j ∈ Finset.range n,sineTerm x j : ℝ):ℂ)*Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.mul_succ,Finset.sum_range_succ,ih,Complex.ofReal_add]
    have pair : ((x:ℂ)*Complex.I)^(2*n) = ((-(x*x):ℝ):ℂ)^n := by
      rw [pow_mul,mul_pow,Complex.I_sq]; push_cast; ring
    simp only [pow_succ _ (2*n),pair,cosineTerm,sineTerm]
    push_cast
    ring

/-- Fifty updates following the constant and linear terms suffice at the actual
fixed-point precision. Both Taylor remainders are covered by one unit. -/
theorem cis_error {x : ℝ} (hx : |x|≤1) :
    |Real.cos x-∑ j ∈ Finset.range 51,cosineTerm x j| ≤ 1/(unit:ℝ) ∧
    |Real.sin x-∑ j ∈ Finset.range 51,sineTerm x j| ≤ 1/(unit:ℝ) := by
  let z := (x:ℂ)*Complex.I
  have hz : ‖z‖≤1 := by simpa [z,Complex.norm_real,Real.norm_eq_abs] using hx
  have h := Complex.exp_bound hz (n:=102) (by decide)
  have ratBound : (103:ℝ)*((Nat.factorial 102:ℝ)*(102:ℝ))⁻¹ ≤ 1/(unit:ℝ) := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) I.unit_pos).mpr
    have hN : 103*2^384 ≤ (Nat.factorial 102)*102 := by decide
    simpa [unit,bits] using (show ((103*2^384:ℕ):ℝ) ≤ (((Nat.factorial 102)*102:ℕ):ℝ) by exact_mod_cast hN)
  have err : ‖Complex.exp z - ∑ m ∈ Finset.range 102,z^m/m.factorial‖ ≤ 1/(unit:ℝ) := by
    exact h.trans ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans ratBound)
  change ‖Complex.exp z - ∑ m ∈ Finset.range (2*51),((x:ℂ)*Complex.I)^m/m.factorial‖ ≤ _ at err
  rw [group_terms] at err
  exact ⟨by simpa [z,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
    using (Complex.abs_re_le_norm _).trans err,
    by simpa [z,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
    using (Complex.abs_im_le_norm _).trans err⟩

end SPA.Trig
