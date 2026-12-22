module
public import ThreeSat.Mesh.Grid
import all ThreeSat.Mesh.Grid
@[expose] public section


/-! A telescoping lower bound for the denominator in Euler's limit
formula. No estimate for Gamma at large imaginary parts is needed. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

def factor (n : ℕ) : ℝ := ((n:ℝ)+1)*(n+3)/(n+2:ℝ)^2

theorem factor_nn (n : ℕ) : 0 ≤ factor n := by unfold factor; positivity

theorem factor_prod (n : ℕ) :
    ∏ k ∈ range n, factor k = ((n:ℝ)+2)/(2*(n+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ,ih,factor]
    push_cast
    field_simp
    ring

theorem shift_atom {z : ℂ} {a c : ℝ} (_hc : 0 ≤ c)
    (hb : c*‖z‖^2 ≤ ‖z‖^2-a^2) :
    c*‖z‖^2 ≤ ‖z+a‖*‖z-a‖ := by
  rw [← norm_mul,show (z+a)*(z-a) = z^2- (a:ℂ)^2 by ring]
  refine hb.trans ?_
  have hw := norm_sub_norm_le (z^2) ((a:ℂ)^2)
  simpa only [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hw

variable {z : ℂ} {a : ℝ} (hz : 1/2 ≤ z.re) (ha : |a| ≤ 9/20)
include hz ha

theorem base_shift : 1/6 * ‖z‖^2 ≤ ‖z+a‖*‖z-a‖ := by
  refine shift_atom (by norm_num) ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  nlinarith only [he,pow_le_pow_left₀ (by norm_num) (hz.trans (Complex.re_le_norm z)) 2]

theorem high_shift (n : ℕ) :
    factor n * ‖z+↑(n+1:ℕ)‖^2 ≤ ‖z+a+↑(n+1:ℕ)‖*‖z-a+↑(n+1:ℕ)‖ := by
  rw [add_right_comm z,sub_add_eq_add_sub]
  refine shift_atom (factor_nn n) ?_
  have he : |a| * ((n:ℝ)+2) ≤ ‖z+↑(n+1:ℕ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    push_cast
    simp only [Complex.add_re,Complex.natCast_re,Complex.one_re]
    nlinarith only [hz,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (n:ℝ)+2),
      Nat.cast_nonneg (α:=ℝ) n]
  have hw := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_abs] at hw
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hw]

theorem product_shift (n : ℕ) :
    (1/12:ℝ) * (∏ j ∈ range (n+1), ‖z+j‖)^2 ≤
      (∏ j ∈ range (n+1), ‖z+a+j‖) * ∏ j ∈ range (n+1), ‖z-a+j‖ := by
  have hp : (1:ℝ)/2 ≤ ∏ k ∈ range n, factor k := by
    rw [factor_prod,le_div_iff₀ (by positivity)]; linarith
  rw [← Finset.prod_pow,← prod_mul_distrib,prod_range_succ',prod_range_succ']
  simp only [Nat.cast_zero,add_zero]
  have he := Finset.prod_le_prod₀ (s:=range n)
    (fun j _ => mul_nonneg (factor_nn j) (sq_nonneg ‖z+↑(j+1:ℕ)‖))
    (fun j _ => high_shift hz ha j)
  rw [prod_mul_distrib] at he
  have hh := mul_le_mul he (base_shift hz ha) (by positivity)
    (prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply le_trans _ hh
  rw [show (1:ℝ)/12 = 1/2*(1/6) by norm_num]
  calc
    _ = ((1:ℝ)/2 * (∏ j ∈ range n, ‖z+↑(j+1:ℕ)‖^2))*(1/6*‖z‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
      (by positivity)

end ThreeSat.Mesh
