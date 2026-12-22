module
public import ThreeSat.Analytic.Levels
import all ThreeSat.Analytic.Levels
@[expose] public section


/-! Removing the double pole on the first integer mode. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

def quotient (j : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  match j with
  | 0 => fun z => f z/(1+4*z^2)
  | 1 => dslope (dslope f 0) 0
  | _+2 => f

theorem divisor_zero {z : ℂ} (hz : z ∈ strip width) : 1/6 ≤ ‖1+4*z^2‖ := by
  have hw := pow_le_pow_left₀ (abs_nonneg z.im) (show |z.im| ≤ 9/20 from hz) 2
  rw [sq_abs] at hw
  refine le_trans ?_ (Complex.re_le_norm _)
  norm_num [pow_two,Complex.mul_re]
  nlinarith only [hw,sq_nonneg z.re]

theorem divisor_nonzero {z : ℂ} (hz : z ∈ strip width) :
    1+4*z^2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (divisor_zero hz))

theorem quotient_diff (j : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip width)) :
    DifferentiableOn ℂ (quotient j f) (strip width) := by
  match j with
  | 0 => exact hf.div (by fun_prop) (fun _ hz => divisor_nonzero hz)
  | 1 =>
    exact (Complex.differentiableOn_dslope width_mem).mpr
      ((Complex.differentiableOn_dslope width_mem).mpr hf)
  | _+2 => exact hf

variable {j : ℕ} {f : ℂ → ℂ} {z : ℂ}
  (he : j = 1 → f 0 = 0 ∧ deriv f 0 = 0)
include he

theorem quotient_identity (hz : z ∈ strip width) (hn : z ≠ 0) :
    quotient j f z * divisor j z = f z := by
  match j with
  | 0 => exact div_mul_cancel₀ _ (divisor_nonzero hz)
  | 1 =>
    simp only [quotient,divisor,dslope_of_ne _ hn,dslope_same,slope_def_field,
      (he rfl).1,(he rfl).2,sub_zero]
    field_simp
  | _+2 => exact mul_one _

theorem quotient_bound (hz : z ∈ strip width) (hu : width ≤ ‖z‖) :
    ‖quotient j f z‖ ≤ 6 * ‖f z‖ := by
  have hn := norm_pos_iff.mp (width_pos.trans_le hu)
  have he' := congrArg Norm.norm (quotient_identity he hz hn)
  rw [norm_mul] at he'
  have hl : 1/6 ≤ ‖divisor j z‖ := by
    match j with
    | 0 => exact divisor_zero hz
    | 1 =>
      simp only [divisor,norm_pow]
      exact le_trans (by norm_num [width]) (pow_le_pow_left₀ width_pos.le hu 2)
    | _+2 => norm_num [divisor]
  linarith only [mul_le_mul_of_nonneg_left hl (norm_nonneg (quotient j f z)),he']

theorem quotient_growth (hf : DifferentiableOn ℂ f (strip width))
    {M : ℝ} (hb : ∀ z ∈ strip width, ‖f z‖ ≤ M) :
    Growth width (quotient j f) := by
  have hw : Metric.closedBall (0:ℂ) width ⊆ strip width := by
    intro w h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact (Complex.abs_im_le_norm w).trans h
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) width).exists_bound_of_continuousOn
    ((quotient_diff j hf).continuousOn.mono hw)
  refine Growth.bound (M:=max C (6*M)) ?_
  intro w h
  rcases le_total ‖w‖ width with hh|hh
  · exact (hC w (by simpa using hh)).trans (le_max_left _ _)
  exact (quotient_bound he h hh).trans ((mul_le_mul_of_nonneg_left (hb w h) (by norm_num)).trans
    (le_max_right _ _))

theorem quotient_test {g : ℝ → ℝ} (hf : DifferentiableOn ℂ f (strip width))
    (hb : ∀ z ∈ strip width, ‖f z‖ ≤ 33000) (hg : ∀ x : ℝ, f x = g x) :
    Test width g (divisor j) 200000 := by
  refine ⟨_,quotient_diff j hf,quotient_growth he hf hb,fun x hx => ?_,fun u hu x => ?_⟩
  · exact (quotient_identity he (by simpa [strip] using width_pos.le)
      (Complex.ofReal_ne_zero.mpr hx)).trans (hg x)
  · have hh := line_mem hu.le x
    have hw : width ≤ ‖Mesh.line u x‖ := by
      simpa only [line_im,hu] using Complex.abs_im_le_norm (Mesh.line u x)
    exact (quotient_bound he hh hw).trans ((mul_le_mul_of_nonneg_left (hb _ hh)
      (by norm_num)).trans (by norm_num))

end ThreeSat.Analytic
