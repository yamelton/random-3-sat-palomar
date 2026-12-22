module
public import ThreeSat.Mesh.Sum
import all ThreeSat.Mesh.Sum
@[expose] public section


/-! Lattice spacing and real-valued quadrature. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

def shrink (D : ℝ) (f : ℂ → ℂ) (z : ℂ) := f (z/D)

def abscissa (D : ℝ) (n : ℤ) := (1/2+(n:ℝ))/D
def mesh (D : ℝ) (f : ℝ → ℝ) := ∑' n : ℤ, f (abscissa D n) / D

variable {f : ℂ → ℂ} {d D : ℝ} (hd : 0 < d) (hD : 0 < D)

include hD

theorem Regular.rescale (h : Regular d f) :
    Regular (D*d) (Mesh.shrink D f) := by
  obtain ⟨C,hC,hb⟩ := h.decay
  have he (z : ℂ) (hz : z ∈ strip (D*d)) : z/D ∈ strip d := by
    change |(z/D).im| ≤ d
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos hD,div_le_iff₀ hD,mul_comm]
    exact hz
  refine ⟨h.diff.comp (by fun_prop) he,C*(1+D^2),by positivity,fun z hz => ?_⟩
  have hw := hb _ (he z hz)
  rw [Complex.div_ofReal_re] at hw
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have := sq_nonneg (z.re/D)
  have ha : (z.re/D)^2*D^2 = z.re^2 := by rw [← mul_pow,div_mul_cancel₀ _ hD.ne']
  nlinarith only [this,ha,sq_nonneg D]

theorem shrink_edge (f : ℂ → ℂ) (u : ℝ) : edge (shrink D f) (D*u) = D*edge f u := by
  have he (x : ℝ) : line (D*u) x / D = line u (x/D) := by
    apply Complex.ext <;> simp only [line_re,line_im,Complex.div_ofReal_re,
      Complex.div_ofReal_im,mul_comm D u,mul_div_cancel_right₀ _ hD.ne']
  unfold edge shrink
  simp_rw [he]
  simpa only [smul_eq_mul,abs_of_pos hD] using Measure.integral_comp_div
    (fun x => ‖f (line u x)‖) D

include hd
theorem Regular.apply (h : Regular d f) {g : ℝ → ℝ} (he : ∀ x : ℝ, f x = g x) :
    Summable (fun n => g (abscissa D n)/D) ∧
    |mesh D g - ∫ x, g x| ≤ drop (D*d)*(edge f (-d)+edge f d) := by
  have ha : ∀ x : ℝ, shrink D f x = (g (x/D):ℂ) := by
    intro x; rw [shrink,← Complex.ofReal_div,he]
  have hw := (h.rescale hD).rule (mul_pos hD hd) (1/2)
  have hs := (h.rescale hD).summable (mul_pos hD hd) (1/2)
  have hg : Summable (fun n => g (abscissa D n)) := by
    simpa only [abscissa,ha,Complex.reCLM_apply,Complex.ofReal_re] using (Complex.reCLM.hasSum hs.hasSum).summable
  refine ⟨hg.div_const D,?_⟩
  rw [← mul_neg,shrink_edge hD,shrink_edge hD,← mul_add,mul_left_comm] at hw
  simp_rw [ha] at hw
  rw [← Complex.ofReal_tsum,integral_complex_ofReal,Measure.integral_comp_div,
    abs_of_pos hD,smul_eq_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hw
  rw [mesh,tsum_div_const,← mul_div_cancel_left₀ (∫ x, g x) hD.ne',
    ← sub_div,abs_div,abs_of_pos hD,div_le_iff₀ hD,mul_comm _ D]
  exact hw

end ThreeSat.Mesh
