module
public import SPAnalysis.RadialKernel
import all SPAnalysis.RadialKernel
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators
namespace SurveyPropagation.Fourier

def fieldShare (a b : Factor) : ℝ := (a:ℝ)/((a:ℝ)+(b:ℝ))

private theorem share_pos (a b : Factor) : 0 < fieldShare a b :=
  div_pos a.2.1 (add_pos a.2.1 b.2.1)

private theorem share_lt (a b : Factor) : fieldShare a b < 1 :=
  (div_lt_one (add_pos a.2.1 b.2.1)).mpr (lt_add_of_pos_right _ b.2.1)

theorem fieldShare_complement (a b : Factor) : 1-fieldShare a b=fieldShare b a := by
  unfold fieldShare; rw [add_comm (b:ℝ) (a:ℝ)]
  field_simp [(add_pos a.2.1 b.2.1).ne']
  ring

theorem fieldAmplitude_mul_scale (a b : Factor) :
    fieldAmplitude a b * radialScale (fieldShare a b) = siteRatio a b := by
  have d := add_pos a.2.1 b.2.1
  have ab := (mul_pos a.2.1 b.2.1).le
  rw [radialScale, fieldShare_complement]
  unfold fieldShare siteRatio fieldAmplitude
  rw [add_comm (b:ℝ) (a:ℝ),div_mul_div_comm,← sq,Real.sqrt_div ab,Real.sqrt_sq d.le,
    ← mul_div_assoc,Real.mul_self_sqrt ab]

private theorem radial_root (a b : Factor) (r : ℕ) :
    radialMap (fieldShare a b) r
      ((fieldAmplitude a b * radialScale (fieldShare a b) : ℝ):ℂ) =
      (((root a b:ℝ):ℂ)^r) := by
  rw [fieldAmplitude_mul_scale]
  unfold radialMap
  norm_cast
  congr 1
  have d := (add_pos a.2.1 b.2.1).ne'
  have w := (normalizer_pos a b).ne'
  change ((a:ℝ)/((a:ℝ)+(b:ℝ))-(a:ℝ)*(b:ℝ)/((a:ℝ)+(b:ℝ)))/
    (1-(a:ℝ)*(b:ℝ)/((a:ℝ)+(b:ℝ))) = (a:ℝ)*(1-(b:ℝ))/normalizer a b
  unfold normalizer at w ⊢
  field_simp [d,w]

def radialPartial (a b : Factor) (r N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), radialCoeff (fieldShare a b) r n * ((siteRatio a b:ℝ):ℂ)^n

/-- The deterministic expansion approximates the actual root update, uniformly
in the requested moment order. The amplitude is exactly that of the input pair. -/
theorem root_radial_tail (a b : Factor) (r N : ℕ) :
    ‖(((root a b:ℝ):ℂ)^r)-radialPartial a b r N‖ ≤
      4*(Real.sqrt (1/2))^N*(fieldAmplitude a b)^N := by
  have pos : 0 ≤ fieldAmplitude a b := Real.sqrt_nonneg _
  have cap : fieldAmplitude a b ≤ 1 := by
    simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ a.2.2 b.2.1.le b.2.2)
  have bound := radial_tail (share_pos a b) (share_lt a b) pos cap r N
  rwa [radial_root,fieldAmplitude_mul_scale] at bound

end SurveyPropagation.Fourier
