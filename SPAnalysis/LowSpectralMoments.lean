module
public import SPAnalysis.KernelIntegrals
import all SPAnalysis.KernelIntegrals
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

namespace SurveyPropagation.Fourier

theorem density_mass (m : ℕ) : (∫ t : ℝ, density (m+1) t) = 4*(2:ℝ)⁻¹^(m+1)/((m:ℝ)+1) := by
  simpa using positive_density_reconstruction m 0

theorem moment_density_integrable (n h : ℕ) (hn : 0 < n) : Integrable (fun t : ℝ => t^h*density n t) := by
  apply (weighted_density_integrable n h hn).mono' (((continuous_id.pow h).mul (density_continuous n hn)).aestronglyMeasurable)
  exact ae_of_all _ fun t => by
    simp only [Pi.mul_apply,Pi.pow_apply,id_eq,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (density_nonneg n t),le_refl]

def massMoment (n j : ℕ) : ℝ := ∫ t : ℝ, t^j*density n t

theorem moment_zero (n : ℕ) : massMoment (n+1) 0=4*(2:ℝ)⁻¹^(n+1)/((n:ℝ)+1) := by
  simpa [massMoment] using density_mass n

theorem moment_step (n h : ℕ) (hn : 0 < n) :
    massMoment n (h+2)=((n:ℝ)+1)*((n:ℝ)+2)*massMoment (n+2) h-((n:ℝ)/2)^2*massMoment n h := by
  have eqn (t : ℝ) : t^(h+2)*density n t =
      ((n:ℝ)+1)*((n:ℝ)+2)*(t^h*density (n+2) t)-((n:ℝ)/2)^2*(t^h*density n t) := by
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    have nz : node n t≠0 := by
      intro e; have h' := congrArg Complex.re e; simp [node] at h'; linarith
    rw [density_step n t nz,pow_add]
    field_simp; ring
  unfold massMoment
  simp_rw [eqn]
  have ia := (moment_density_integrable (n+2) h (by omega)).const_mul (((n:ℝ)+1)*((n:ℝ)+2))
  have ib := (moment_density_integrable n h hn).const_mul (((n:ℝ)/2)^2)
  rw [integral_sub ia ib,integral_const_mul,integral_const_mul]

theorem mode_one_moments :
    (∫ t : ℝ, density 1 t)=2 ∧ (∫ t : ℝ, t^2*density 1 t)=1/2 ∧ (∫ t : ℝ, t^4*density 1 t)=5/8 := by
  have a := moment_step 1 0 (by decide)
  have b := moment_step 3 0 (by decide)
  have c := moment_step 1 2 (by decide)
  have m1 := moment_zero 0
  have m3 := moment_zero 2
  have m5 := moment_zero 4
  norm_num at a b c m1 m3 m5
  refine ⟨by simpa [massMoment] using m1,?_,?_⟩
  · change massMoment 1 2=_; linarith only [a,m1,m3]
  · change massMoment 1 4=_; linarith only [a,b,c,m1,m3,m5]

theorem mode_zero_fourth : (∫ t : ℝ, t^4*density 0 t)=1/2 := by
  have ae : ∀ᵐ t : ℝ, t≠0 := by simp [ae_iff]
  have eqn : (fun t : ℝ => t^4*density 0 t) =ᵐ[volume] (fun t => 2*(t^2*density 2 t)) := by
    filter_upwards [ae] with t ht
    have nz : node 0 t ≠ 0 := by intro e; exact ht (by simpa [node] using congrArg Complex.im e)
    have step := density_step 0 t nz
    norm_num at step
    rw [step]; ring
  rw [integral_congr_ae eqn,integral_const_mul]
  have a := moment_step 2 0 (by decide)
  have m2 := moment_zero 1
  have m4 := moment_zero 3
  norm_num at a m2 m4
  change 2*massMoment 2 2=_
  linarith only [a,m2,m4]

end SurveyPropagation.Fourier
