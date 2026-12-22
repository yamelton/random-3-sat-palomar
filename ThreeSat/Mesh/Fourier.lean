module
public import ThreeSat.Mesh.Strip
import all ThreeSat.Mesh.Strip
@[expose] public section


/-! Exponential decay of the Fourier coefficients in terms of edge
integrals on the strip. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

open Complex (I)

def carrier (t : ℝ) (z : ℂ) := Complex.exp ((-2*π*t:ℝ)*z*I)
def sectionR (f : ℂ → ℂ) (x : ℝ) := f x

theorem carrier_norm (t : ℝ) (z : ℂ) : ‖carrier t z‖ = exp (2*π*t*z.im) := by
  rw [carrier,Complex.norm_exp]
  congr 1
  simp

variable {d u : ℝ} {f : ℂ → ℂ}

theorem Regular.modulate (h : Regular d f) (t : ℝ) :
    Regular d (fun z => carrier t z * f z) := by
  obtain ⟨C,hC,hb⟩ := h.decay
  refine ⟨DifferentiableOn.mul (by unfold carrier; fun_prop) h.diff,
    exp (|2*π*t| * d)*C,by positivity,fun z hz => ?_⟩
  rw [norm_mul,carrier_norm,mul_assoc]
  apply mul_le_mul _ (hb z hz) (by positivity) (by positivity)
  exact exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)))

theorem Regular.fourier_eq (h : Regular d f) (t : ℝ) (hu : |u| ≤ d) :
    𝓕 (sectionR f) t = ∫ x, carrier t (line u x) * f (line u x) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,← (h.modulate t).shift hu]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,sectionR,carrier,← Complex.ofReal_mul]
  congr 4
  ring

def edge (f : ℂ → ℂ) (u : ℝ) := ∫ x, ‖f (line u x)‖

theorem Regular.fourier_bound (h : Regular d f) (t : ℝ) (hu : |u| ≤ d) :
    ‖𝓕 (sectionR f) t‖ ≤ exp (2*π*t*u)*edge f u := by
  rw [h.fourier_eq t hu,edge,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,carrier_norm,line_im]

theorem Regular.big (h : Regular d f) (hd : 0 < d) :
    sectionR f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  obtain ⟨C,hC,hb⟩ := h.decay
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  have hw := hb x (by simpa [strip] using hd.le)
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹),← div_eq_mul_inv,
    le_div_iff₀ (sq_pos_of_ne_zero (norm_pos_iff.mp hx))]
  change ‖f x‖ * x^2 ≤ C
  linarith only [show ‖f x‖*(1+x^2) ≤ C from hw,norm_nonneg (f x)]

theorem Regular.continuous (h : Regular d f) (hd : 0 < d) : Continuous (sectionR f) := by
  simpa [sectionR] using h.cont (show |(0:ℝ)| ≤ d by simpa using hd.le)

theorem Regular.coeffs (h : Regular d f) (hd : 0 < d) (n : ℕ) :
    ‖𝓕 (sectionR f) (↑n)‖ ≤ exp (-2*π*d)^n * edge f (-d) ∧
    ‖𝓕 (sectionR f) (-(↑n))‖ ≤ exp (-2*π*d)^n * edge f d := by
  rw [← Real.exp_nat_mul]
  constructor
  · convert h.fourier_bound n (show |-d| ≤ d by simp [abs_of_pos hd]) using 3; ring
  · convert h.fourier_bound (-n) (show |d| ≤ d by rw [abs_of_pos hd]) using 3; ring

end ThreeSat.Mesh
