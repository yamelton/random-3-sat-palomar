module
public import SPAnalysis.GramDirection
import all SPAnalysis.GramDirection
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

private theorem segment_energy (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (fi : ∀ i, IntegrableOn (f i) (Ioc (0:ℝ) 1)) {B : ℝ} (b0 : 0 ≤ B)
    (bound : ∀ t ∈ Ioc (0:ℝ) 1, (∑ i ∈ s, (f i t)^2) ≤ B) :
    (∑ i ∈ s, (∫ t in Ioc (0:ℝ) 1, f i t)^2) ≤ B := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let v (i : ℕ) := ∫ t, f i t ∂μ
  let S := ∑ i ∈ s, (v i)^2
  let F (t : ℝ) := ∑ i ∈ s, v i*f i t
  have s0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have terms (i : ℕ) : Integrable (fun t => v i*f i t) μ := (fi i).const_mul _
  have hi : Integrable F μ := integrable_finset_sum _ fun i _ => terms i
  have eqn : (∫ t, F t ∂μ)=S := by
    dsimp only [F,S]; rw [integral_finset_sum _ (fun i _ => terms i)]
    simp_rw [integral_const_mul,sq]; rfl
  have each : ∀ᵐ t ∂μ, F t ≤ Real.sqrt (S*B) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have cs := Finset.sum_mul_sq_le_sq_mul_sq s v (fun i => f i t)
    have ht' := mul_le_mul_of_nonneg_left (bound t ht) s0
    exact Real.le_sqrt_of_sq_le (cs.trans ht')
  have endb := integral_mono_ae hi (integrable_const (μ := μ) (Real.sqrt (S*B))) each
  rw [eqn] at endb
  have mass : μ.real univ=1 := by simp [μ,measureReal_def]
  rw [integral_const,mass,one_smul] at endb
  have sqb := (sq_le_sq₀ s0 (Real.sqrt_nonneg _)).mpr endb
  rw [Real.sq_sqrt (mul_nonneg s0 b0)] at sqb
  change S ≤ B
  by_cases hp : 0<S
  · exact le_of_mul_le_mul_left (by simpa only [sq] using sqb) hp
  · exact (not_lt.mp hp).trans b0

theorem integrated_gram_bound (ρ : ℝ≥0) (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    (a input : ℕ → ℝ) (a0 : ∀ i, 0 < a i) {q D : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ D)
    (frame : ∀ t : Icc (0:ℝ) 1, ∀ (s : Finset ℕ) (g : ModeSpace),
      (∑ j ∈ s, a j*(inner ℝ (attenuationMap ρ (mixedWarnings u v t) (unitCoord j)) g)^2) ≤ q*‖g‖^2)
    (gap : ∀ j, |shock ρ u v j| ≤ a j*|input j|)
    (inputSum : ∀ N : ℕ, (∑ j ∈ Finset.range N, a j/((j:ℝ)+1)*(input j)^2) ≤ D) (s : Finset ℕ) :
    (∑ j ∈ s, a j/((j:ℝ)+1)*(Response.mean (Response.pairLaw ρ v) (Response.rootTest (j+1))-
      Response.mean (Response.pairLaw ρ u) (Response.rootTest (j+1)))^2) ≤ q^2*D := by
  let A (i : ℕ) := a i/((i:ℝ)+1)
  let R (i : ℕ) (t : ℝ) := (ρ:ℝ)*Response.insertionChange ρ (mixedWarnings u v (Response.clip t)) u v (Response.rootTest (i+1))
  let f (i : ℕ) (t : ℝ) := Real.sqrt (A i)*R i t
  have apos (i : ℕ) : 0 ≤ A i := div_nonneg (a0 i).le (by positivity)
  have fi (i : ℕ) : IntegrableOn (f i) (Ioc (0:ℝ) 1) := (Response.variation_integrable ρ u v (i+1)).2.const_mul _
  have br (t : ℝ) (_ : t ∈ Ioc (0:ℝ) 1) : (∑ i ∈ s, (f i t)^2) ≤ q^2*D := by
    simp only [f,mul_pow,Real.sq_sqrt (apos _)]
    exact direction_energy ρ (mixedWarnings u v (Response.clip t)) u v hu hv a input a0 q0 (frame _) gap inputSum s
  have res := segment_energy s f fi (mul_nonneg (sq_nonneg _) d0) br
  simp only [f,integral_const_mul,mul_pow,Real.sq_sqrt (apos _)] at res
  simp_rw [Response.variation ρ u v]
  exact res

end SurveyPropagation.Fourier
