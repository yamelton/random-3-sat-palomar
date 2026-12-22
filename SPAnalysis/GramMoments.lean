module
public import SPAnalysis.LowSpectralMoments
import all SPAnalysis.LowSpectralMoments
public import SPAnalysis.FourierUpdates
import all SPAnalysis.FourierUpdates
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SurveyPropagation.Fourier

/-- The signed integer recurrence used to tabulate the full Gram integrals. -/
def gramNumerator : ℕ → ℕ → ℤ
  | 0, _ => 1
  | j+1, n => (n*(n+1):ℕ)*gramNumerator j (n+2) - (n*n:ℕ)*gramNumerator j n

private theorem even_whole (j n : ℕ) (hn : 0<n) :
    massMoment n (2*j) = 4*(gramNumerator j n:ℝ)/((n:ℝ)*2^(n+2*j)) := by
  induction j generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Nat.mul_zero,moment_zero]
    simp only [gramNumerator,Int.cast_one,mul_one,Nat.add_zero,← inv_pow,Nat.cast_succ,
      div_eq_mul_inv,mul_inv_rev]
    ring
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,moment_step n (2*j) hn,ih (n+2) (by omega),ih n hn]
    simp only [gramNumerator,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_one,Nat.cast_ofNat]
    rw [show n+2+2*j=(n+2*j)+2 by omega,show n+(2*j+2)=(n+2*j)+2 by omega,pow_add]
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have z : (n:ℝ)+2≠0 := by positivity
    field_simp [np.ne',z]

/-- Analytic value of every full positive-frequency even moment used by
the matrix checker; this includes all polynomial orders through degree 32. -/
theorem even_half_moment (j n : ℕ) (hn : 0<n) :
    (∫ t in Ioi (0:ℝ), t^(2*j)*density n t) =
      2*(gramNumerator j n:ℝ)/((n:ℝ)*2^(n+2*j)) := by
  have hi := moment_density_integrable n (2*j) hn
  have h := half_integral hi (fun t => by rw [density_even,show (-t)^(2*j)=t^(2*j) by simp [pow_mul]])
  have whole := even_whole j n hn
  change (∫ t : ℝ, t^(2*j)*density n t)=_ at whole
  rw [h] at whole
  calc
    _ = (2 * (∫ t in Ioi (0:ℝ), t^(2*j)*density n t))/2 := by ring
    _ = _ := by rw [whole]; ring

/-- The exceptional zero-mode polynomial uses the weight t² g₀ = 2 g₂. -/
theorem even_zero_moment (j : ℕ) :
    (∫ t in Ioi (0:ℝ), t^(2*j)*(t^2*density 0 t)) =
      4*(gramNumerator j 2:ℝ)/((2:ℝ)*2^(2+2*j)) := by
  have eqn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0:ℝ)), t^(2*j)*(t^2*density 0 t)=2*(t^(2*j)*density 2 t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have nz : node 0 t ≠ 0 := by
      intro e; exact (ne_of_gt (show 0<t from ht)) (by simpa [node] using congrArg Complex.im e)
    have st := density_step 0 t nz
    norm_num at st
    rw [st]; ring
  rw [integral_congr_ae eqn,integral_const_mul,even_half_moment j 2 (by decide)]
  push_cast; ring

end SurveyPropagation.Fourier
