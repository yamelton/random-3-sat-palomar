module
public import SPAnalysis.PositiveModeIdentity
import all SPAnalysis.PositiveModeIdentity
public import SPAnalysis.ZeroModeIdentity
import all SPAnalysis.ZeroModeIdentity
public import SPAnalysis.RadialCopies
import all SPAnalysis.RadialCopies
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SurveyPropagation.Fourier

/-- At mode zero use the polynomial continuation at the mesh origin. -/
def continuousMomentMode (r n : ℕ) (t : ℝ) : ℝ :=
  if n=0 then 2*((zeroPolynomials r).1.eval t*density 2 t)
  else signedCoefficient r (n,t)

theorem moment_mode_ae (r n : ℕ) : continuousMomentMode r n =ᵐ[volume]
    fun t => signedCoefficient r (n,t) := by
  by_cases hn : n=0
  · subst n; simpa [continuousMomentMode,signedCoefficient] using! (zero_coefficient_density_ae r).symm
  · exact ae_of_all _ fun t => by simp [continuousMomentMode,hn]

theorem moment_mode_integrable (r n : ℕ) : Integrable (continuousMomentMode r n) := by
  have h := signed_coefficient_int r
  exact (Measure.ae_count_iff.mp ((integrable_prod_iff h.aestronglyMeasurable).mp h).1 n).congr
    (moment_mode_ae r n).symm

def finiteMomentSpectrum (V : ℝ) (r N : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (N+1), ((r:ℝ)+1)/4 * V^n * continuousMomentMode r n t

private theorem physical (z : ℝ) : ∃ a b : Factor, fieldDifference (a,b)=z := by
  let f (x : ℝ) : Factor := ⟨Real.exp (-max x 0),Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
  refine ⟨f (-z), f z, ?_⟩
  simp only [fieldDifference,f,Real.log_exp]
  rcases le_total 0 z with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]; ring
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]; ring

/-- Whole-line inverse cosine transform, for every spatial argument and
every finite mode cutoff. This identifies the kernels used on both sides
of the Poisson summation step. The moment index in the paper is r+1. -/
theorem spatial_cosine_transform (z V : ℝ) (r N : ℕ) :
    (∫ t : ℝ, Real.cos (t*z)*finiteMomentSpectrum V r N t)=truncatedSpatialMoment z V (r+1) N := by
  obtain ⟨a,b,hz⟩ := physical z
  let f (n : ℕ) (t : ℝ) := Real.cos (t*z)*continuousMomentMode r n t
  have fi (n : ℕ) : Integrable (f n) := by
    have i := moment_mode_integrable r n
    apply i.norm.mono' ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable.mul i.aestronglyMeasurable)
    filter_upwards [] with t
    change ‖Real.cos (t*z)*continuousMomentMode r n t‖ ≤ ‖continuousMomentMode r n t‖
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have swap (n : ℕ) : (∫ t : ℝ, f n t)=∫ t : ℝ, Real.cos (t*fieldDifference (a,b))*
      (density n t*(coefficient (node n t) (r+1)).re) := by
    apply integral_congr_ae
    filter_upwards [moment_mode_ae r n] with t ht
    simp only [f,ht,hz,signedCoefficient]
  let s := fieldShare a b
  have insert (j : ℕ) : (((r:ℝ)+1)/4*V^(j+1))*(∫ t, f (j+1) t) =
      (V*radialScale s)^(j+1)*((radialCoeff s (r+1) (j+1)).re+(radialCoeff (1-s) (r+1) (j+1)).re)/2 := by
    rw [swap, mul_right_comm,positive_cosine_coefficient, mul_pow]; dsimp only [s]; ring
  have zero : (((r:ℝ)+1)/4*V^(0:ℕ))*(∫ t, f 0 t)=(s^(r+1)+(1-s)^(r+1)-1)/2 := by
    rw [pow_zero,mul_one,swap,fieldShare_complement a b]; exact zero_cosine_coefficient a b r
  have terms (t : ℝ) : Real.cos (t*z)*finiteMomentSpectrum V r N t =
    ∑ n ∈ Finset.range (N+1), (((r:ℝ)+1)/4*V^n)*f n t := by
    rw [finiteMomentSpectrum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; dsimp [f]; ring
  simp_rw [terms,integral_finset_sum _ (fun i _ => (fi i).const_mul _), integral_const_mul]
  rw [Finset.sum_range_succ',zero,spatial_expansion,←hz,logistic_field_share]
  simp_rw [insert]; dsimp only [s]; ring

end SurveyPropagation.Fourier
