module
public import ThreeSat.Mesh.Gamma
import all ThreeSat.Mesh.Gamma
@[expose] public section


/-! The shifted densities for the two Mellin variables both reduce
to one family indexed by a nonnegative integer. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

open Complex (I)

def ab (n : ℕ) := ((n:ℝ)+1)/2
def arg (n : ℕ) (z : ℂ) : ℂ := ab n + z*I
def den (n : ℕ) := 2*π*n.factorial
def kernel (n : ℕ) (z : ℂ) :=
  Complex.Gamma (arg n z)*Complex.Gamma (arg n (-z))/(den n:ℂ)
def density (n : ℕ) (x : ℝ) :=
  ‖Complex.Gamma (arg n x)‖^2/den n

theorem ab_lower (n : ℕ) : 1/2 ≤ ab n := by unfold ab; linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem den_pos (n : ℕ) : 0 < den n := by unfold den; positivity
theorem density_nn (n : ℕ) (x : ℝ) : 0 ≤ density n x := div_nonneg (sq_nonneg _) (den_pos _).le

theorem arg_re (n : ℕ) (z : ℂ) : (arg n z).re = ab n-z.im := by simp [arg,sub_eq_add_neg]
theorem arg_im (n : ℕ) (z : ℂ) : (arg n z).im = z.re := by simp [arg]
theorem arg_real (n : ℕ) (x : ℝ) : arg n (-x) = conj (arg n x) := by simp [arg]
theorem kernel_val (n : ℕ) (x : ℝ) : kernel n x = density n x := by
  rw [kernel,arg_real,Complex.Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    density,Complex.ofReal_div,Complex.ofReal_pow]

variable {d : ℝ} (hd : d ≤ 9/20)
include hd

theorem kernel_bound (n : ℕ) {z : ℂ} (hz : z ∈ strip d) :
    ‖kernel n z‖ ≤ 12 * density n z.re := by
  have he : arg n z = arg n z.re - z.im := by
    apply Complex.ext <;> simp [arg_re,arg_im]
  have hw : arg n (-z) = conj (arg n z.re + z.im) := by
    apply Complex.ext <;> simp [arg_re,arg_im]
  rw [kernel,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos _),
    density,← mul_div_assoc,he,hw,Complex.Gamma_conj,Complex.norm_conj,mul_comm _ ‖_‖]
  apply div_le_div_of_nonneg_right _ (den_pos n).le
  exact gamma_shift (by simpa only [arg_re,Complex.ofReal_im,sub_zero] using ab_lower n)
    (le_trans hz hd)

theorem kernel_diff (n : ℕ) : DifferentiableOn ℂ (kernel n) (strip d) := by
  intro z hz
  have hh := abs_le.mp (le_trans hz hd)
  have he : 0 < (arg n z).re := by rw [arg_re]; linarith [ab_lower n]
  have hw : 0 < (arg n (-z)).re := by rw [arg_re,Complex.neg_im]; linarith [ab_lower n]
  apply DifferentiableAt.differentiableWithinAt
  exact (((Complex.differentiableAt_Gamma _ (gamma_right he)).comp z
    (show DifferentiableAt ℂ (arg n) z by unfold arg; fun_prop)).mul
    ((Complex.differentiableAt_Gamma _ (gamma_right hw)).comp z
      (show DifferentiableAt ℂ (fun w => arg n (-w)) z by unfold arg; fun_prop))).div_const _

omit hd in
theorem density_decay (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, density n x * (1+x^2)^k ≤ C := by
  let G (j : ℕ) := ‖Complex.Gamma ((ab n+j:ℝ):ℂ)‖
  refine ⟨(G 0+G k)^2*2^k/den n,div_nonneg (by positivity) (den_pos _).le,fun x => ?_⟩
  have he (j : ℕ) : |x|^j * ‖Complex.Gamma (arg n x)‖ ≤ G j := by
    have hh : 0 < (arg n x).re := by simp [arg_re]; linarith [ab_lower n]
    simpa [arg_im,arg_re,G] using gamma_decay hh j
  have h₀ : ‖Complex.Gamma (arg n x)‖ ≤ G 0+G k := by
    simpa using (he 0).trans (le_add_of_nonneg_right (show 0 ≤ G k from norm_nonneg _))
  have hk := (he k).trans (le_add_of_nonneg_left (show 0 ≤ G 0 from norm_nonneg _))
  rw [density,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (den_pos n).le
  rcases le_total (x^2) 1 with h|h
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (sq_nonneg _)
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 1+x^2 ≤ 2*x^2 by linarith) k)
      (sq_nonneg ‖Complex.Gamma (arg n x)‖)).trans
    have hw := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow,← pow_mul,mul_comm k,pow_mul,sq_abs] at hw
    rw [mul_pow 2]
    linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (2:ℝ)^k)]

def Growth (d : ℝ) (f : ℂ → ℂ) :=
  ∃ (k : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ z ∈ strip d, ‖f z‖ ≤ c*(1+z.re^2)^k

theorem kernel_regular (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip d))
    (hg : Growth d f) :
    Regular d (fun z => kernel n z * f z) := by
  obtain ⟨k,c,hc,h⟩ := hg
  obtain ⟨C,hC,hb⟩ := density_decay n (k+1)
  refine ⟨(kernel_diff hd _).mul hf,12*c*C,by positivity,fun z hz => ?_⟩
  rw [norm_mul]
  have ha := mul_le_mul (kernel_bound hd n hz) (h z hz) (norm_nonneg _)
    (mul_nonneg (by norm_num) (density_nn _ _))
  apply (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1+z.re^2)).trans
  have he := hb z.re
  rw [pow_succ] at he
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 12*c)]

end ThreeSat.Mesh
