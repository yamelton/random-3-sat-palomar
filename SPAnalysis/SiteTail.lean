module
public import SPAnalysis.Spectral
import all SPAnalysis.Spectral
public import SPAnalysis.Score
import all SPAnalysis.Score
@[expose] public section


noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators ComplexConjugate NNReal

namespace SurveyPropagation.Fourier

def fieldAmplitude (a b : Factor) : ℝ := Real.sqrt ((a:ℝ)*(b:ℝ))
def siteRatio (a b : Factor) : ℝ := (a:ℝ)*(b:ℝ)/((a:ℝ)+(b:ℝ))

private theorem amplitude_pos (a b : Factor) : 0 < fieldAmplitude a b := Real.sqrt_pos.2 (mul_pos a.2.1 b.2.1)

private theorem amplitude_le_one (a b : Factor) : fieldAmplitude a b ≤ 1 := by
  simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ a.2.2 b.2.1.le b.2.2)

private theorem ratio_le_half (a b : Factor) : siteRatio a b ≤ fieldAmplitude a b/2 := by
  have h := Real.sq_sqrt (mul_nonneg a.2.1.le b.2.1.le)
  change (fieldAmplitude a b)^2 = (a:ℝ)*(b:ℝ) at h
  have amgm : 2*fieldAmplitude a b ≤ (a:ℝ)+(b:ℝ) := by
    nlinarith [sq_nonneg ((a:ℝ)-(b:ℝ)),a.2.1,b.2.1,amplitude_pos a b]
  apply (div_le_iff₀ (add_pos a.2.1 b.2.1)).2
  nlinarith [mul_nonneg (amplitude_pos a b).le (sub_nonneg.mpr amgm)]

theorem site_mode_tail_point (N : ℕ) (a b : Factor) :
    let w := siteRatio a b
    let tail := -Real.log (1-w) - ∑ j ∈ Finset.range N, w^(j+1)/(j+1:ℕ)
    0 ≤ tail ∧ tail ≤ (1/2:ℝ)^N/(N+1:ℕ)*(fieldAmplitude a b)^N := by
  let w := siteRatio a b
  have hw : 0 ≤ w := div_nonneg (mul_nonneg a.2.1.le b.2.1.le) (add_pos a.2.1 b.2.1).le
  have hw' : w ≤ 1/2 := (ratio_le_half a b).trans (div_le_div_of_nonneg_right (amplitude_le_one a b) (by norm_num))
  have hs := (hasSum_nat_add_iff' N).mpr (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |w| < 1 by rw [abs_of_nonneg hw]; linarith))
  let c := (1/2:ℝ)^N/(N+1:ℕ)*(fieldAmplitude a b)^N
  have geom : HasSum (fun j : ℕ => (1/2:ℝ)^(j+1)) 1 := by
    convert (hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)) using 1
    norm_num
  have bound (j : ℕ) : w^(j+N+1)/(j+N+1:ℝ) ≤ c*((1/2:ℝ)^(j+1)) := by
    have hp : w^N ≤ (fieldAmplitude a b/2)^N := pow_le_pow_left₀ hw (ratio_le_half a b) _
    have hq : w^(j+1) ≤ (1/2:ℝ)^(j+1) := pow_le_pow_left₀ hw hw' _
    have hmul := mul_le_mul hp hq (pow_nonneg hw _) (pow_nonneg (div_nonneg (amplitude_pos a b).le (by norm_num)) _)
    rw [show j+N+1=N+(j+1) by omega,pow_add]
    calc _ ≤ ((fieldAmplitude a b/2)^N*(1/2:ℝ)^(j+1))/(N+1:ℕ) :=
               div_le_div₀ (mul_nonneg (pow_nonneg (div_nonneg (amplitude_pos a b).le (by norm_num)) _) (by positivity))
                 hmul (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
         _ = _ := by unfold c; rw [show fieldAmplitude a b/2 = fieldAmplitude a b*(1/2) by ring, mul_pow]; ring
  dsimp only
  change 0 ≤ -Real.log (1-w)-(∑ j ∈ Finset.range N, w^(j+1)/(j+1:ℕ)) ∧ -Real.log (1-w)-(∑ j ∈ Finset.range N, w^(j+1)/(j+1:ℕ)) ≤ c
  simp only [Nat.cast_add_one]
  rw [← hs.tsum_eq]
  constructor
  · exact tsum_nonneg fun n => div_nonneg (pow_nonneg hw _) (by positivity)
  · have h := hs.summable.tsum_le_tsum (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using bound j) (geom.summable.mul_left c)
    rwa [(geom.mul_left c).tsum_eq, mul_one] at h

theorem amplitude_transform (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (N : ℕ) :
    (∫ ab, (fieldAmplitude ab.1 ab.2)^N ∂(fields k hk α x : Measure (Factor × Factor))) =
      damping (countRate k α) (productLaw (k-1) (by omega) x) N 0 := by
  have amp (a b : Factor) : mode (node N 0) a * conj (mode (node N 0) b) = ((fieldAmplitude a b)^N : ℝ) := by
    have nr : node N 0 = ((N:ℝ)/2:ℝ) := by apply Complex.ext <;> simp [node]
    unfold mode
    rw [nr,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_exp,
      Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add]
    congr 1
    have h := Real.log_sqrt (mul_nonneg a.2.1.le b.2.1.le)
    change Real.log (fieldAmplitude a b) = _ at h
    rw [Real.log_mul a.2.1.ne' b.2.1.ne'] at h
    rw [← Real.exp_log (amplitude_pos a b), ← Real.exp_nat_mul]
    congr 1
    linarith only [congrArg (fun t => (N:ℝ)*t) h]
  have hh := fields_mode k hk α x (z := node N 0) (show 0 ≤ (N:ℝ)/2 by positivity)
  simp_rw [amp] at hh
  rw [integral_complex_ofReal] at hh
  exact Complex.ofReal_inj.mp hh

/-- Positive-mode truncation for the true site correction, with the
damping at the last retained mode computed from the SP warning law. -/
theorem site_mode_tail (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (N : ℕ) :
    let dμ := (fields k hk α x : Measure (Factor × Factor))
    let err (ab : Factor × Factor) := -Real.log (1-siteRatio ab.1 ab.2) -
      ∑ j ∈ Finset.range N, (siteRatio ab.1 ab.2)^(j+1)/(j+1:ℕ)
    0 ≤ ∫ ab, err ab ∂dμ ∧ ∫ ab, err ab ∂dμ ≤
      (1/2:ℝ)^N/(N+1:ℕ)*damping (countRate k α) (productLaw (k-1) (by omega) x) N 0 := by
  dsimp only
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let c := (1/2:ℝ)^N/(N+1:ℕ)
  let A (ab : Factor × Factor) := (fieldAmplitude ab.1 ab.2)^N
  let err (ab : Factor × Factor) := -Real.log (1-siteRatio ab.1 ab.2) -
      ∑ j ∈ Finset.range N, (siteRatio ab.1 ab.2)^(j+1)/(j+1:ℕ)
  have hi : Integrable A μ := by
    have hm : Measurable A := by unfold A fieldAmplitude; fun_prop
    apply (integrable_const (μ := μ) (1:ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun ab => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (amplitude_pos _ _).le _)]; exact pow_le_one₀ (amplitude_pos _ _).le (amplitude_le_one _ _)
  have hE : Integrable err μ := by
    have hm : Measurable err := by unfold err siteRatio; fun_prop
    apply (hi.const_mul c).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun ab => by
      have h := site_mode_tail_point N ab.1 ab.2
      change |err ab| ≤ _ 
      rw [abs_of_nonneg h.1]
      exact h.2
  constructor
  · exact integral_nonneg fun ab => (site_mode_tail_point N ab.1 ab.2).1
  · have hh := integral_mono hE (hi.const_mul c) fun ab => (site_mode_tail_point N ab.1 ab.2).2
    rw [integral_const_mul] at hh
    change (∫ ab, err ab ∂μ) ≤ c*(∫ ab, (fieldAmplitude ab.1 ab.2)^N ∂(fields k hk α x : Measure (Factor × Factor))) at hh
    rwa [amplitude_transform] at hh

end SurveyPropagation.Fourier
