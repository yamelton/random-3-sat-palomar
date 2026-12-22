module
public import SPAnalysis.RootRadial
import all SPAnalysis.RootRadial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators NNReal
namespace SurveyPropagation.Fourier

private def basis (r i : ℕ) (z : ℂ) := (-z)^(r-i)/(1-z)^r

private theorem basis_smooth (r i n : ℕ) : ContDiffAt ℂ n (basis r i) 0 := by
  unfold basis
  apply ContDiffAt.div
  · fun_prop
  · fun_prop
  · simp

private theorem expand_radial (s : ℝ) (r : ℕ) : radialMap s r =
    fun z => ∑ i ∈ Finset.range (r+1),
      ((s:ℂ)^i * r.choose i) * basis r i z := by
  funext z
  rw [radialMap,div_pow,sub_eq_add_neg,add_pow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold basis; ring

private theorem basis_deriv (r n : ℕ) (w : ℕ → ℂ) (t : Finset ℕ) :
    iteratedDeriv n (fun z => ∑ i ∈ t, w i * basis r i z) 0 =
      ∑ i ∈ t, w i * iteratedDeriv n (basis r i) 0 := by
  induction t using Finset.induction_on with
  | empty =>
    have eqn := iteratedDeriv_const_mul (0:ℂ)
      (show ContDiffAt ℂ n (fun _ : ℂ => (1:ℂ)) 0 from contDiffAt_const)
    simpa using eqn
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have single : ContDiffAt ℂ n (fun z => w i * basis r i z) 0 :=
      contDiffAt_const.mul (basis_smooth r i n)
    have rest : ContDiffAt ℂ n (fun z => ∑ j ∈ t, w j * basis r j z) 0 :=
      ContDiffAt.sum (fun j _ => contDiffAt_const.mul (basis_smooth r j n))
    rw [show (fun z => w i * basis r i z + ∑ j ∈ t, w j * basis r j z) =
      (fun z => w i * basis r i z) + (fun z => ∑ j ∈ t, w j*basis r j z) by rfl,
      iteratedDeriv_add single rest, ih, iteratedDeriv_const_mul (w i) (basis_smooth r i n)]

/-- Each coefficient depends continuously on the field share. -/
theorem radialCoeff_continuous (r n : ℕ) : Continuous (fun s => radialCoeff s r n) := by
  simp_rw [radialCoeff, expand_radial, basis_deriv]
  fun_prop

private theorem partial_meas (r N : ℕ) :
    Measurable fun ab : Factor × Factor => (radialPartial ab.1 ab.2 r N).re := by
  apply Complex.measurable_re.comp
  unfold radialPartial
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · apply (radialCoeff_continuous r i).measurable.comp
    unfold fieldShare; fun_prop
  · unfold siteRatio; fun_prop

theorem partial_integrable (μ : Measure (Factor × Factor)) [IsFiniteMeasure μ] (r N : ℕ) :
    Integrable (fun ab => (radialPartial ab.1 ab.2 r N).re) μ := by
  let B : ℝ := 4*(Real.sqrt (1/2))^N
  apply (integrable_const (μ:=μ) (B+1)).mono' (partial_meas r N).aestronglyMeasurable
  filter_upwards [] with ab
  let R := (root ab.1 ab.2:ℝ)^r
  let P := (radialPartial ab.1 ab.2 r N).re
  have amp : fieldAmplitude ab.1 ab.2 ≤ 1 := by
    simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
  have rb : |R-P| ≤ B*(fieldAmplitude ab.1 ab.2)^N := by
    simpa only [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans (root_radial_tail ab.1 ab.2 r N)
  have e := rb.trans (mul_le_of_le_one_right (show 0≤B by dsimp [B]; positivity)
    (pow_le_one₀ (show 0≤fieldAmplitude ab.1 ab.2 from Real.sqrt_nonneg _) amp))
  have root_cap : |R| ≤ 1 := by
    rw [abs_of_nonneg (show 0≤R from pow_nonneg (root ab.1 ab.2).2.1 _)]
    exact pow_le_one₀ (root ab.1 ab.2).2.1 (root ab.1 ab.2).2.2.le
  have v := abs_add_le (P-R) R
  rw [sub_add_cancel,abs_sub_comm] at v
  exact v.trans (add_le_add e root_cap)

/-- Averaging the finite radial expansion against the actual Poisson fields
costs at most 4·2^{-N/2} times their zero-frequency attenuation. -/
theorem expected_root_radial_tail (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (r N : ℕ) :
    |moment (update k hk α x) r -
      ∫ ab, (radialPartial ab.1 ab.2 r N).re ∂(fields k hk α x : Measure (Factor × Factor))| ≤
      4*(Real.sqrt (1/2))^N * damping (countRate k α) (productLaw (k-1) (by omega) x) N 0 := by
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let R (ab : Factor × Factor) := (root ab.1 ab.2:ℝ)^r
  let P (ab : Factor × Factor) := (radialPartial ab.1 ab.2 r N).re
  let V (ab : Factor × Factor) := (fieldAmplitude ab.1 ab.2)^N
  let B : ℝ := 4*(Real.sqrt (1/2))^N
  have err (ab : Factor × Factor) : |R ab-P ab| ≤ B*V ab := by
    have ref := Complex.abs_re_le_norm ((((root ab.1 ab.2:ℝ):ℂ)^r)-radialPartial ab.1 ab.2 r N)
    simpa only [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re]
      using ref.trans (root_radial_tail ab.1 ab.2 r N)
  have ri : Integrable R μ := by
    have mr : Measurable R := (measurable_subtype_coe.comp measurable_root).pow_const r
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' mr.aestronglyMeasurable
    filter_upwards [] with ab
    change |(root ab.1 ab.2:ℝ)^r| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (root ab.1 ab.2).2.1 r)]
    exact pow_le_one₀ (root ab.1 ab.2).2.1 (root ab.1 ab.2).2.2.le
  have vi : Integrable V μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (show Measurable V by unfold V fieldAmplitude; fun_prop).aestronglyMeasurable
    filter_upwards [] with ab
    have cap : fieldAmplitude ab.1 ab.2 ≤ 1 := by
      simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
    change |fieldAmplitude ab.1 ab.2 ^ N| ≤ 1
    have av : 0≤fieldAmplitude ab.1 ab.2 := Real.sqrt_nonneg _
    rw [abs_of_nonneg (pow_nonneg av N)]
    exact pow_le_one₀ av cap
  have pi' : Integrable P μ := partial_integrable μ r N
  have att : (∫ ab, V ab ∂μ) = damping (countRate k α) (productLaw (k-1) (by omega) x) N 0 := by
    simpa only [zero_mul,Real.cos_zero,mul_one] using fields_cos k hk α x N 0
  have actual : moment (update k hk α x) r = ∫ ab, R ab ∂μ := by
    simp only [moment,update,ProbabilityMeasure.toMeasure_map,integral_map measurable_root.aemeasurable
      (show Measurable (fun t : Message => (t:ℝ)^r) by fun_prop).aestronglyMeasurable]
    rfl
  rw [actual,← integral_sub ri pi',← att,← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun ab => R ab-P ab) (vi.const_mul B) (ae_of_all _ err)

end SurveyPropagation.Fourier
