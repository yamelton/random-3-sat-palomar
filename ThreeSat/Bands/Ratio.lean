module
public import ThreeSat.Bands.Buffer
import all ThreeSat.Bands.Buffer
@[expose] public section


/-! The two exceptional modes use the same normalized bound as
the regular rows. At mode one the factor lost by moving away from
frequency zero is exactly restored by the shifted divisor. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

variable {a b : ℂ} {u x : ℝ} {j : ℕ}

theorem shift_norm (ha : 1/2 ≤ ‖a‖) (hb : ‖b‖ ≤ width) :
    ‖a+b‖ ≤ 2*‖a‖ := by
  rw [Analytic.width] at hb
  linarith only [norm_add_le a b,ha,hb]

theorem off_one (j : ℕ) (hj : j ≠ 1) (x : ℝ) :
    1/2 ≤ ‖(Spectrum.root j x).val-1‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp only [Spectrum.root,Spectrum.node,Complex.sub_re,Complex.one_re]
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j; norm_num
  have hh : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  exact (show (1:ℝ)/2 ≤ ((j:ℝ)+1)/2-1 by linarith).trans (le_abs_self _)

theorem divisor_cmp (hj : j ≠ 1) (hu : |u| ≤ width) (x : ℝ) :
    ‖divisor j x‖ ≤ 6*‖divisor j (Mesh.line u x)‖ := by
  match j with
  | 0 =>
    rw [divisor]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,Analytic.width] at hh
    have he : ‖1+4*(x:ℂ)^2‖ = 1+4*x^2 := by
      rw [← show ((1+4*x^2:ℝ):ℂ) = 1+4*(x:ℂ)^2 by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
    norm_num [pow_two,Complex.mul_re,Mesh.line_re,Mesh.line_im]
    nlinarith only [hh,sq_nonneg x]
  | 1 => contradiction
  | _+2 => norm_num [divisor]

theorem mode_ratio (j : ℕ) (x : ℝ) (hu : |u| ≤ width)
    (hb : ‖b‖ ≤ width)
    (h1 : j = 1 → ‖(Spectrum.root j x).val+b-1‖ = ‖Mesh.line u x‖) :
    ‖((Spectrum.root j x).val+b)*((Spectrum.root j x).val+b-1)‖^2 * ‖divisor j x‖ ≤
      96 * ‖(Spectrum.root j x).val*((Spectrum.root j x).val-1)‖^2 *
        ‖divisor j (Mesh.line u x)‖ := by
  let a := (Spectrum.root j x).val
  have ha : 1/2 ≤ ‖a‖ := (Spectrum.root j x).2.trans (Complex.re_le_norm _)
  have he := pow_le_pow_left₀ (norm_nonneg _) (shift_norm ha hb) 2
  rw [norm_mul,norm_mul,mul_pow,mul_pow]
  by_cases hj : j = 1
  · have hx : ‖a-1‖ = ‖(x:ℂ)‖ := by
      rw [show a-1=(x:ℂ)*I by apply Complex.ext <;> norm_num [a,hj,Spectrum.root,Spectrum.node],
        norm_mul,Complex.norm_I,mul_one]
    rw [h1 hj,show ‖(Spectrum.root j x).val-1‖ = _ from hx,hj,divisor,norm_pow,norm_pow]
    subst j
    have hw : ‖a+b‖^2 ≤ 96*‖a‖^2 := by nlinarith only [he,sq_nonneg ‖a‖]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖Mesh.line u x‖))
      (sq_nonneg ‖(x:ℂ)‖)).trans_eq (by unfold a; ring)
  have hw := pow_le_pow_left₀ (norm_nonneg _) (shift_norm (off_one j hj x) hb) 2
  rw [show (Spectrum.root j x).val-1+b = (Spectrum.root j x).val+b-1 by ring] at hw
  exact (mul_le_mul (mul_le_mul he hw (by positivity) (by positivity))
    (divisor_cmp hj hu x) (by positivity) (by positivity)).trans_eq (by unfold a; ring)

theorem shifted_front (j n : ℕ) (x : ℝ) (hu : |u| ≤ width)
    (hb : b = (u:ℂ) ∨ b = -(u:ℂ)) :
    ‖coeff ((Spectrum.root j x).val+b) (n+2)‖^2 * ‖divisor j x‖ ≤
      96 * frontBuffer n (Spectrum.root j x) * ‖divisor j (Mesh.line u x)‖ := by
  have hw : ‖b‖ ≤ width := by rcases hb with rfl|rfl <;> simpa using hu
  have he := mode_ratio j x hu hw (fun hj => by
    subst j
    rw [← Real.sqrt_sq (norm_nonneg _),← Real.sqrt_sq (norm_nonneg (Mesh.line u x))]
    congr 1
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    rcases hb with rfl|rfl <;> norm_num [Complex.normSq_apply,Spectrum.root,Spectrum.node,line_re,line_im] <;> ring)
  have hh := front_shift (Spectrum.root j x) (hw.trans (by norm_num [width])) n
  let a := (Spectrum.root j x).val
  let c := (Info.weight n:ℂ) * coeff (a+b-2) n
  rw [coeff_factor,mul_assoc ((a+b)*(a+b-1)),norm_mul,mul_pow]
  rw [mul_assoc (a*(a-1)),norm_mul,mul_pow] at hh
  calc
    _ = ‖(a+b)*(a+b-1)‖^2 * ‖divisor j x‖ * ‖c‖^2 := by unfold c a; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he (sq_nonneg ‖c‖)).trans (by
      have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg (divisor j (Mesh.line u x)))
      unfold c a
      linarith only [hh'])

end ThreeSat.Bands
