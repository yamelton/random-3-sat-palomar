module
public import SPAnalysis.ExpectedSite
import all SPAnalysis.ExpectedSite
public import SPAnalysis.LowSpectralMoments
import all SPAnalysis.LowSpectralMoments
public import SPAnalysis.CoordinateGram
import all SPAnalysis.CoordinateGram
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

def positiveDensity (ω : Frequencies) : ℝ := if ω.1=0 then 0 else density ω.1 ω.2

theorem density_positive_modes : Integrable positiveDensity frequencyMeasure := by
  have m : Measurable positiveDensity := by
    apply measurable_from_prod_countable_right
    intro n; cases n with
    | zero => simp [positiveDensity]
    | succ n => simpa [positiveDensity] using density_meas (n+1)
  have pos (ω : Frequencies) : 0 ≤ positiveDensity ω := by
    unfold positiveDensity; split <;> first | exact le_rfl | exact density_nonneg ..
  have i (n : ℕ) : Integrable (fun t : ℝ => positiveDensity (n,t)) := by
    cases n with
    | zero => simp [positiveDensity]
    | succ n => simpa [positiveDensity] using weighted_density_integrable (n+1) 0 (by omega)
  have hs : Summable (fun n => ∫ t : ℝ, positiveDensity (n,t)) := by
    apply (summable_nat_add_iff 1).mp
    have sg := (summable_nat_add_iff 1).mpr (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).summable
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => pos _) _ (sg.mul_left 4)
    intro n
    simp only [positiveDensity,Nat.succ_ne_zero,if_false,density_mass]
    exact div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact (integrate_modes m pos i hs.hasSum).1

def responseFeature (ρ : ℝ≥0) (w : Law) (ω : Frequencies) : ℝ :=
  Real.sqrt (density ω.1 ω.2)*(damping ρ w ω.1 ω.2-1)

theorem response_meas (ρ : ℝ≥0) (w : Law) : Measurable (responseFeature ρ w) :=
  measurable_from_prod_countable_right fun n => (density_meas n).sqrt.mul ((damping_measurable ρ w n).sub measurable_const)

theorem lift_zero {f : ℝ → ℝ} (fm : Measurable f) (fi : Integrable f) :
    Integrable (fun ω : Frequencies => if ω.1=0 then f ω.2 else 0) frequencyMeasure := by
  let F (n : ℕ) (t : ℝ) := if n=0 then f t else 0
  have m : Measurable (Function.uncurry F) := by
    apply measurable_from_prod_countable_right; intro n; cases n <;> simp [F,fm]
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun n => ?_,?_⟩
  · cases n <;> simpa [F] using (by first | exact fi | exact (integrable_zero ℝ ℝ volume))
  · apply integrable_count_iff.mpr
    have eqn (n : ℕ) : ‖∫ t : ℝ, ‖F n t‖‖ = if n=0 then ‖∫ t, ‖f t‖‖ else 0 := by
      by_cases hn : n=0 <;> simp [F,hn]
    change Summable (fun n : ℕ => ‖∫ t : ℝ, ‖F n t‖‖)
    simp_rw [eqn]; exact (hasSum_ite_eq 0 _).summable

theorem response_mem (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) : MemLp (responseFeature ρ w) 2 frequencyMeasure := by
  let f (t : ℝ) := -(siteSpectrum ρ w 0 t)
  have fm : Measurable f := ((density_meas 0).mul ((damping_measurable ρ w 0).sub measurable_const)).neg
  have fi : Integrable f := (site_spectrum_integrable ρ w hw 0).neg
  have base := (lift_zero fm fi).add density_positive_modes
  apply (memLp_two_iff_integrable_sq (response_meas ρ w).aestronglyMeasurable).mpr
  apply base.mono' ((response_meas ρ w).pow_const 2).aestronglyMeasurable
  apply ae_of_all; intro ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have pos : 0 ≤ damping ρ w ω.1 ω.2 := Real.exp_nonneg _
  have up := damping_le_one ρ w ω.1 ω.2
  have small : (damping ρ w ω.1 ω.2-1)^2 ≤ 1-damping ρ w ω.1 ω.2 := by nlinarith only [mul_nonneg pos (sub_nonneg.mpr up)]
  rw [responseFeature,mul_pow,Real.sq_sqrt (density_nonneg ..)]
  refine (mul_le_mul_of_nonneg_left small (density_nonneg ..)).trans ?_
  rcases ω with ⟨n,t⟩
  cases n with
  | zero => simp [positiveDensity,f,siteSpectrum]; ring_nf; exact le_rfl
  | succ n =>
    simp only [Pi.add_apply,positiveDensity,Nat.succ_ne_zero,if_false,zero_add]
    exact mul_le_of_le_one_right (density_nonneg ..) (sub_le_self _ pos)

def responseVector (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) : ModeSpace := (response_mem ρ w hw).toLp _

theorem response_rep (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    (fun ω => responseVector ρ w hw ω) =ᵐ[frequencyMeasure] responseFeature ρ w := (response_mem ρ w hw).coeFn_toLp

end SurveyPropagation.Fourier
