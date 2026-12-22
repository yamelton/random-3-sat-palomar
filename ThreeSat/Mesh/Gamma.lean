module
public import ThreeSat.Mesh.Product
import all ThreeSat.Mesh.Product
@[expose] public section


/-! Uniform comparison of the modulus of the shifted Gamma product
with the real density, and decay of every polynomial order. -/
open MeasureTheory Set Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

open Complex (Gamma GammaSeq GammaSeq_tendsto_Gamma)

theorem gamma_right {z : ℂ} (h : 0 < z.re) (m : ℕ) : z ≠ -m := by
  intro he; simp [he] at h; exact (not_lt.mpr (Nat.cast_nonneg _)) h

theorem denom_pos {z : ℂ} (h : 0 < z.re) (n : ℕ) :
    0 < ∏ j ∈ range (n+1), ‖z+j‖ :=
  prod_pos fun j _ => norm_pos_iff.mpr (by rw [Ne,add_eq_zero_iff_eq_neg]; exact gamma_right h j)

theorem seq_eq (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq z n‖ = ((n:ℝ)^z.re * (n.factorial:ℝ)) / ∏ j ∈ range (n+1), ‖z+j‖ := by
  rw [Complex.GammaSeq,norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos hn,
    Complex.norm_natCast,norm_prod]

theorem gamma_shift {z : ℂ} {a : ℝ} (hz : 1/2 ≤ z.re) (ha : |a| ≤ 9/20) :
    ‖Gamma (z+a)‖ * ‖Gamma (z-a)‖ ≤ 12*‖Gamma z‖^2 := by
  apply le_of_tendsto_of_tendsto ((GammaSeq_tendsto_Gamma (z+a)).norm.mul
    (GammaSeq_tendsto_Gamma (z-a)).norm) (((GammaSeq_tendsto_Gamma z).norm.pow 2).const_mul 12)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change ‖GammaSeq (z+a) n‖ * ‖GammaSeq (z-a) n‖ ≤ 12*‖GammaSeq z n‖^2
  rw [seq_eq _ hn,seq_eq _ hn,seq_eq _ hn,div_mul_div_comm,div_pow,← mul_div_assoc,
    Complex.add_re,Complex.sub_re,Complex.ofReal_re,mul_mul_mul_comm,
    ← Real.rpow_add (Nat.cast_pos.mpr hn),add_add_sub_cancel,← sq,← two_mul,mul_comm (2:ℝ) z.re,
    Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two]
  have h₁ := denom_pos (z:=z+a) (by simp; linarith [(abs_le.mp ha).1]) n
  have h₂ := denom_pos (z:=z-a) (by simp; linarith [(abs_le.mp ha).2]) n
  have h₃ := denom_pos (z:=z) (by linarith) n
  rw [div_le_div_iff₀ (mul_pos h₁ h₂) (by positivity)]
  have he := mul_le_mul_of_nonneg_left (product_shift hz ha n)
    (show 0 ≤ 12*((n:ℝ)^z.re * (n.factorial:ℝ))^2 by positivity)
  linarith only [he]

theorem gamma_bound {z : ℂ} (h : 0 < z.re) :
    ‖Gamma z‖ ≤ ‖Gamma z.re‖ := by
  apply le_of_tendsto_of_tendsto (GammaSeq_tendsto_Gamma z).norm (GammaSeq_tendsto_Gamma z.re).norm
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [seq_eq _ hn,Complex.ofReal_re]
  refine div_le_div_of_nonneg_left (by positivity) (denom_pos (by simpa) n) ?_
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j hj
  rw [← Complex.ofReal_natCast,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  simpa only [Complex.add_re,Complex.ofReal_re] using
    (Complex.re_le_norm (z+((j:ℝ):ℂ)))

theorem gamma_decay {z : ℂ} (h : 0 < z.re) (n : ℕ) :
    |z.im| ^ n * ‖Gamma z‖ ≤ ‖Gamma (z.re+n:ℝ)‖ := by
  induction n generalizing z with
  | zero => simpa using gamma_bound h
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    have hi := ih (z:=z+1) (by simpa using add_pos h zero_lt_one)
    rw [Complex.Gamma_add_one _ (fun he => (by simp [he] at h)),norm_mul] at hi
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Complex.abs_im_le_norm z) (norm_nonneg (Gamma z))) (pow_nonneg (abs_nonneg z.im) n)
    apply hh.trans
    simpa only [Complex.add_im,Complex.one_im,add_zero,Complex.add_re,Complex.one_re,
      Nat.cast_succ,← add_assoc,add_right_comm z.re 1] using hi

end ThreeSat.Mesh
