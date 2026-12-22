module
public import ThreeSat.Reference.Variation
import all ThreeSat.Reference.Variation
@[expose] public section


/-! A real Bessel inequality on the unit circle. We only need
nonnegative frequencies, with real coefficients. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Hardy

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section


abbrev OnCircle (f : ℂ → ℂ) := ContinuousOn f (sphere 0 1)
def coefficient (f : ℂ → ℂ) (i : ℕ) := (circleAverage (fun z => conj z ^ i * f z) 0 1).re
def energy (f : ℂ → ℂ) := circleAverage (fun z => ‖f z‖^2) 0 1
def residual (f : ℂ → ℂ) (a : ℝ) (i : ℕ) (z : ℂ) := f z - (a:ℂ)*z^i

variable {f : ℂ → ℂ} {a M : ℝ}

theorem residual_c (hf : OnCircle f) (a : ℝ) (i : ℕ) : OnCircle (residual f a i) :=
  hf.sub (by fun_prop)

theorem power_conj {z : ℂ} (hz : z ∈ sphere (0:ℂ) |(1:ℝ)|) (i : ℕ) :
    conj z ^ i * z ^ i = 1 := by
  simp only [mem_sphere,dist_zero_right,abs_one] at hz
  rw [← mul_pow,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

theorem orthogonal {i j : ℕ} (h : i < j) (a : ℝ) :
    circleAverage (fun z => conj z^j*((a:ℂ)*z^i)) 0 1 = 0 := by
  have he : circleAverage (fun z => (a:ℂ)*z^(j-i)) 0 1 = 0 := by
    refine DiffContOnCl.circleAverage ?_ |>.trans ?_
    · constructor <;> fun_prop
    simp [Nat.sub_ne_zero_of_lt h]
  have hi := ContinuousOn.circleIntegrable (c:=(0:ℂ)) zero_le_one
    (f:=fun z => (a:ℂ)*z^(j-i)) (by fun_prop)
  have hc := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hi
  rw [he,map_zero] at hc
  refine Eq.trans (circleAverage_congr_sphere ?_) hc
  intro z hz
  change conj z^j*((a:ℂ)*z^i) = conj ((a:ℂ)*z^(j-i))
  rw [map_mul,map_pow,Complex.conj_ofReal,← Nat.sub_add_cancel h.le,pow_add]
  rw [show ∀ x : ℂ, conj z^(j-i)*conj z^i*(x*z^i) =
    x*conj z^(j-i)*(conj z^i*z^i) by intro x; ring,power_conj hz, mul_one]
  simp

theorem later (hf : OnCircle f) {i j : ℕ} (h : i < j) :
    coefficient (residual f a i) j = coefficient f j := by
  have h₁ := ContinuousOn.circleIntegrable zero_le_one
    (f:=fun z => conj z ^ j*f z) ((show ContinuousOn (fun z : ℂ => conj z ^ j) _
      by fun_prop).mul hf)
  have h₂ := ContinuousOn.circleIntegrable (c:=(0:ℂ)) zero_le_one
    (f:=fun z => conj z^j*((a:ℂ)*z^i)) (by fun_prop)
  have ha : (fun z => conj z ^ j * residual f a i z) =
      (fun z => conj z ^ j*f z) - (fun z => conj z ^ j*((a:ℂ)*z^i)) :=
    funext fun _ => mul_sub .. 
  rw [coefficient,ha,circleAverage_sub h₁ h₂,orthogonal h,sub_zero]
  rfl

theorem norm_step (z w : ℂ) (a : ℝ) (hw : ‖w‖ = 1) :
    ‖z-(a:ℂ)*w‖^2 = ‖z‖^2 + a^2 - 2*a*(conj w*z).re := by
  have he : w.re*w.re+w.im*w.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hw,one_pow]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  linear_combination a^2 * he

theorem energy_step (hf : OnCircle f) (a : ℝ) (i : ℕ) :
    energy (residual f a i) = energy f + a^2 - 2*a*coefficient f i := by
  let g (z : ℂ) := conj z ^ i * f z
  have hc : ContinuousOn g (sphere (0:ℂ) 1) :=
    (show ContinuousOn (fun z : ℂ => conj z^i) _ by fun_prop).mul hf
  let e (z : ℂ) := ‖f z‖^2
  have h₁ := ContinuousOn.circleIntegrable zero_le_one (f:=e) (hf.norm.pow 2)
  have h₂ := ContinuousOn.circleIntegrable (c:=0) zero_le_one (f:=fun _ => a^2)
    continuousOn_const
  have h₃ := ContinuousOn.circleIntegrable zero_le_one
    (f:=fun z => (2*a) • (Complex.reCLM ∘ g) z) (by
      have := Complex.continuous_re.comp_continuousOn hc
      simpa only [Function.comp_def,Complex.reCLM_apply] using! this.const_smul (2*a))
  have he : circleAverage (fun z => ‖residual f a i z‖^2) 0 1 =
      circleAverage ((e + fun _ => a^2) - fun z => (2*a) • (Complex.reCLM ∘ g) z) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    simp only [mem_sphere,dist_zero_right,abs_one] at hz
    simp only [residual,norm_step _ (z^i) _ (by rw [norm_pow,hz,one_pow]),map_pow,
      Pi.sub_apply,Pi.add_apply,smul_eq_mul,Function.comp_apply,Complex.reCLM_apply,e,g]
  rw [energy,he,circleAverage_sub (h₁.add h₂) h₃,circleAverage_add h₁ h₂,circleAverage_const,
    circleAverage_fun_smul,Complex.reCLM.circleAverage_comp_comm
      (ContinuousOn.circleIntegrable zero_le_one hc),smul_eq_mul]
  rfl

theorem energy_nn (f : ℂ → ℂ) : 0 ≤ energy f := by
  rw [energy,circleAverage,smul_eq_mul]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    (fun _ _ => sq_nonneg _))

theorem bessel (hf : OnCircle f) (n i : ℕ) :
    (∑ j ∈ range n, coefficient f (i+j)^2) ≤ energy f := by
  induction n generalizing f i with
  | zero => simpa using energy_nn f
  | succ n ih =>
    rw [sum_range_succ',add_zero]
    have he := ih (residual_c hf (coefficient f i) i) (i+1)
    rw [energy_step hf] at he
    have hh (j : ℕ) : coefficient f (i+(j+1)) =
        coefficient (residual f (coefficient f i) i) (i+1+j) := by
      rw [later hf (by omega : i < i+1+j),show i+1+j = i+(j+1) by omega]
    simp_rw [hh]
    linarith only [he]

theorem bessel_bound (hf : OnCircle f) (hb : ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ M)
    (n i : ℕ) : (∑ j ∈ range n, coefficient f (i+j)^2) ≤ M^2 := by
  apply (bessel hf n i).trans
  apply circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable zero_le_one (hf.norm.pow 2))
  intro z hz
  rw [abs_one] at hz
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _ hz) _

theorem coefficient_eq (f : ℂ → ℂ) (i : ℕ) :
    coefficient f i = ((cauchyPowerSeries f 0 1).coeff i).re := by
  have he : circleAverage (fun z => conj z ^ i * f z) 0 1 =
      circleAverage (fun z => z⁻¹ ^ i * f z) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hw : conj z = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using power_conj hz 1)
    simp [hw]
  rw [coefficient,he,circleAverage_eq_circleIntegral one_ne_zero]
  have hw := cauchyPowerSeries_apply f 0 1 i 1
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,one_pow,one_smul] at hw
  rw [hw]
  simp only [sub_zero,one_div,smul_eq_mul,mul_left_comm]

end
end ThreeSat.Hardy
