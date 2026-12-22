module
public import MeasurePort
public import Unified.InversionProofFourier
import all Unified.InversionProofFourier
@[expose] public section


/-! A positive spectral measure via a real autocorrelation. This route
avoids any asymptotic formula for Gamma at large imaginary argument. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def corr (g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ x, g (t+x) * conj (g x)

variable {g : ℝ → ℂ}

private lemma int_conj (h : Integrable g) : Integrable (fun x => conj (g x)) := by
  apply h.mono (Complex.continuous_conj.comp_aestronglyMeasurable h.1)
  exact Eventually.of_forall fun x => (RCLike.norm_conj (g x)).le

theorem corr_int (hg : Integrable g) : Integrable (corr g) := by
  have h := hg.mul_prod (int_conj hg)
  exact (((measurePreserving_add_prod volume volume).integrable_comp h.1).mpr h).integral_prod_left

set_option maxHeartbeats 550000 in
theorem corr_fourier (hg : Integrable g) (w : ℝ) :
    𝓕 (corr g) w = ↑(Complex.normSq (𝓕 g w)) := by
  let f (v : ℝ) := cexp (↑(-2 * π * v * w) * I) * g v
  have h : Integrable f := hg.mulByBounded (by apply Continuous.aestronglyMeasurable; fun_prop)
    ⟨1,fun v => (Complex.norm_exp_ofReal_mul_I _).le⟩
  let j (p : ℝ × ℝ) := f p.1 * conj (f p.2)
  have hj : Integrable j (volume.prod volume) := h.mul_prod (int_conj h)
  have hk := measurePreserving_add_prod (volume : Measure ℝ) volume
  have e : (∫ p : ℝ × ℝ, j (p.1+p.2,p.2) ∂volume.prod volume) =
      (∫ p : ℝ × ℝ, j p ∂volume.prod volume) := by
    have H := integral_map hk.measurable.aemeasurable (hk.map_eq.symm ▸ hj.1)
    rw [hk.map_eq] at H
    exact H.symm
  have hmul (t x : ℝ) : j (t+x,x) =
      cexp (↑(-2 * π * t * w) * I) * (g (t+x) * conj (g x)) := by
    simp only [j,f,map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
    have h₀ : cexp (↑(-2 * π * (t+x) * w) * I) * cexp (↑(-2 * π * x * w) * -I) =
        cexp (↑(-2 * π * t * w) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← h₀]
    ring
  have hi := (hk.integrable_comp hj.1).mpr hj
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,← Complex.mul_conj]
  have eg : 𝓕 g w = ∫ x, f x := Real.fourierIntegral_real_eq_integral_exp_smul g w
  rw [eg,← integral_conj,← integral_prod_mul,← e]
  have J : Integrable (fun p : ℝ × ℝ => j (p.1+p.2,p.2)) (volume.prod volume) := hi
  rw [integral_prod _ J]
  simp_rw [hmul,integral_const_mul]
  rfl

theorem corr_nonneg (hg : Integrable g) (w : ℝ) :
    𝓕 (corr g) w = ↑‖𝓕 (corr g) w‖ := by
  rw [corr_fourier hg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]

def pulse (x : ℝ) := Real.exp (x/2 - Real.exp x)

theorem pulse_int : Integrable pulse := by
  have hl : IntegrableOn pulse (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a:=1/2) (by norm_num) 0).mono'
      (by apply Continuous.aestronglyMeasurable; unfold pulse; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [pulse,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    linarith [Real.exp_pos x]
  have hr : IntegrableOn pulse (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a:= -(1/2)) (by norm_num) 0).mono'
      (by apply Continuous.aestronglyMeasurable; unfold pulse; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [pulse,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    linarith [Real.add_one_le_exp x]
  exact integrableOn_univ.mp (by simpa using hl.union hr)

def phi (x : ℝ) := Real.exp (x/2) / (Real.exp x + 1)

theorem pulse_corr (t : ℝ) :
    corr (fun x => ↑(pulse x)) t = ↑(phi t) := by
  have step (x : ℝ) : pulse (t+x) * pulse x =
      Real.exp (t/2) * (Real.exp x * Real.exp (-(Real.exp t + 1)*Real.exp x)) := by
    unfold pulse
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_add t x]
    congr 1
    ring
  have eq := integral_image_eq_integral_abs_deriv_smul (f:=Real.exp) (f':=Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun x => Real.exp (-(Real.exp t + 1)*x))
  simp only [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _),
    smul_eq_mul,Measure.restrict_univ] at eq
  have he : (∫ x, pulse (t+x)*pulse x) = phi t := by
    simp_rw [step]
    rw [integral_const_mul,← eq,integral_exp_mul_Ioi (by have := Real.exp_pos t; linarith)]
    simp only [phi,mul_zero,Real.exp_zero,neg_div_neg_eq, mul_one_div]
  unfold corr
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul]
  exact (integral_ofReal (𝕜:=ℂ) (μ:=volume) (f:=fun x => pulse (t+x)*pulse x)).trans
    (congrArg (fun r : ℝ => (r:ℂ)) he)

end Stationarity.PoissonMix.Inversion
