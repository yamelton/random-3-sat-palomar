module
public import SurveyLink.Spectrum
import all SurveyLink.Spectrum
public import ThreeSat.Analytic.Sampling
import all ThreeSat.Analytic.Sampling
@[expose] public section


/-! The two weight identities for the actual Fourier measures. -/

open MeasureTheory SurveyPropagation.Fourier
open scoped NNReal
noncomputable section

namespace ThreeSat.Link

theorem canonical : Mesh.Canonical densities := by
  constructor
  · intro n t
    have hh : Mesh.arg n t = node (n+1) t := by
      apply Complex.ext <;> simp [Mesh.arg,Mesh.ab,node]
    rw [Mesh.density,hh,Mesh.den,Spectrum.denominator]
    change density (n+1) t * _ / _ = _
    rw [density,Nat.factorial_succ]
    push_cast
    have hn : (0:ℝ) < n+1 := by positivity
    field_simp
    ring
  · intro t ht
    have he : node 0 t ≠ 0 := by intro hh; exact ht (congrArg Complex.im hh)
    have hh : Mesh.arg 1 t = node (0+2) t := by
      apply Complex.ext <;> norm_num [Mesh.arg,Mesh.ab,node]
    rw [Spectrum.numerator,Mesh.density,hh,Mesh.den]
    change density 0 t / 4 * t ^ 2 = _
    have hs := density_step 0 t he
    rw [density] at hs
    norm_num at hs ⊢
    field_simp at hs ⊢
    nlinarith only [hs]

end ThreeSat.Link
