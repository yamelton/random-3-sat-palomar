module
public import SPAnalysis.RadialReciprocity
import all SPAnalysis.RadialReciprocity
public import SPAnalysis.ModeSeries
import all SPAnalysis.ModeSeries
@[expose] public section


noncomputable section
open MeasureTheory
namespace SurveyPropagation.Fourier

/-- The inverse cosine transform of each individual positive mode equals the
corresponding radial Taylor coefficient, for arbitrary moment and mode orders. -/
theorem positive_cosine_coefficient (a b : Factor) (r j : ℕ) :
    let s := fieldShare a b
    let z := fieldDifference (a,b)
    (((r:ℝ)+1)/4)*(∫ t : ℝ, Real.cos (t*z)*
        (density (j+1) t*(coefficient (node (j+1) t) (r+1)).re)) =
      radialScale s^(j+1)*((radialCoeff s (r+1) (j+1)).re+
        (radialCoeff (1-s) (r+1) (j+1)).re)/2 := by
  let z := fieldDifference (a,b)
  let s := fieldShare a b
  let u := fieldShare b a
  let B : ℝ := 2*radialScale s^(j+1)/((j:ℝ)+1)
  let D (v : ℝ) (h : ℕ) := (rationalCoeff 1 ((v:ℂ)-1) v (j+1) h).re
  let I (h : ℕ) := ∫ t : ℝ, Real.cos (t*z)*(density (j+1) t*(coefficient (node (j+1) t) (h+1)).re)
  let F (p : Message) := B*(insertedScale s p^(j+1)+insertedScale u p^(j+1)-2)
  have cm : Measurable (fun t : ℝ => Real.cos (t*z)) := by fun_prop
  have di : Integrable (density (j+1)) := by simpa using weighted_density_integrable (j+1) 0 (by omega)
  have ii : Integrable (fun t => density (j+1) t*Real.cos (t*z)^2) := by
    apply di.mono' ((density_meas _).mul (cm.pow_const 2)).aestronglyMeasurable
    filter_upwards [] with t
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_nonneg ..) (sq_nonneg _))]
    have q := Real.abs_cos_le_one (t*z)
    apply mul_le_of_le_one_right (density_nonneg ..)
    nlinarith only [sq_abs (Real.cos (t*z)),mul_self_le_mul_self (abs_nonneg _) q]
  have make (p : Message) : HasSum (fun h => I h*(p:ℝ)^(h+1)) (F p) := by
    have hs := warning_mode_series (j+1) _ cm ii p
    have val := positive_mode_generating a b p j
    have comm (t : ℝ) : Real.cos (t*z)*(density (j+1) t*feature (j+1) t p) =
        density (j+1) t*feature (j+1) t p*Real.cos (t*z) := mul_comm _ _
    simp_rw [comm] at hs; rwa [val] at hs
  have range (a b : Factor) : 0≤fieldShare a b ∧ fieldShare a b≤1 :=
    ⟨div_nonneg a.2.1.le (add_pos a.2.1 b.2.1).le,(div_le_one (add_pos a.2.1 b.2.1)).mpr (le_add_of_nonneg_right b.2.1.le)⟩
  have explicit (p : Message) : HasSum (fun h => B*(D s h+D u h)*(p:ℝ)^(h+1)) (F p) := by
    have one := inserted_scale_series (range a b).1 (range a b).2 p (j+1)
    have two := inserted_scale_series (range b a).1 (range b a).2 p (j+1)
    convert! ((one.add two).mul_left B) using 1
    · funext h; dsimp only [D,s,u]; ring
    · dsimp only [F,s,u]; ring
  have mass := warning_series_unique make explicit r
  have es := insertion_radial_exchange s r j
  have eu := insertion_radial_exchange u r j
  change ((j:ℝ)+1)*(radialCoeff s (r+1) (j+1)).re=((r:ℝ)+1)*D s r at es
  change ((j:ℝ)+1)*(radialCoeff u (r+1) (j+1)).re=((r:ℝ)+1)*D u r at eu
  change (((r:ℝ)+1)/4)*I r = radialScale s^(j+1)*
    ((radialCoeff s (r+1) (j+1)).re+(radialCoeff (1-s) (r+1) (j+1)).re)/2
  rw [fieldShare_complement a b,mass]
  calc
    _ = (radialScale s^(j+1)/2)/((j:ℝ)+1) * (((r:ℝ)+1)*D s r+((r:ℝ)+1)*D u r) := by dsimp only [B]; ring
    _ = _ := by
      rw [←es,←eu]
      change _ = radialScale s^(j+1)*((radialCoeff s (r+1) (j+1)).re+(radialCoeff u (r+1) (j+1)).re)/2
      field_simp [(show 0 < (j:ℝ)+1 by positivity).ne']

end SurveyPropagation.Fourier
