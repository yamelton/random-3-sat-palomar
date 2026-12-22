module
public import SPAnalysis.GramLaws
import all SPAnalysis.GramLaws
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal

namespace SurveyPropagation.Fourier

private theorem char_le_amp (n : ℕ) (t : ℝ) (ab : Pair) :
    character n t ab ≤ (fieldAmplitude ab.1 ab.2)^n := by
  rw [character,pair_mode_real]
  exact mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) _) (Real.cos_le_one _)

private theorem factor_int (ρ : ℝ≥0) (w : Law) : Integrable (fun z : Factor => (z:ℝ)) (signLaw ρ w : Measure Factor) := by
  apply (integrable_const (μ := (signLaw ρ w : Measure Factor)) (1:ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg z.2.1.le]; exact z.2.2

private theorem char_int (ρ : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) : Integrable (character n t) (Response.pairLaw ρ w : Measure Pair) := by
  have hm : Measurable (character n t) := by
    change Measurable (fun z : Pair => character n t z)
    simp only [character,pair_mode_real,fieldAmplitude,fieldDifference]; fun_prop
  exact (integrable_const (μ := (Response.pairLaw ρ w : Measure Pair)) (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (char_bound n t))

theorem mode_one_upper (ρ : ℝ≥0) (w : Law) (t : ℝ) :
    damping ρ w 1 t ≤ Real.exp (-(ρ:ℝ)*moment w 1) := by
  let ν := (signLaw ρ w : Measure Factor)
  have hi := factor_int ρ w
  have bound (ab : Pair) : character 1 t ab ≤ ((ab.1:ℝ)+(ab.2:ℝ))/2 := by
    have ch := char_le_amp 1 t ab
    rw [pow_one] at ch
    apply ch.trans
    have hs := Real.sq_sqrt (mul_nonneg ab.1.2.1.le ab.2.2.1.le)
    have sqrtPos := Real.sqrt_nonneg ((ab.1:ℝ)*(ab.2:ℝ))
    unfold fieldAmplitude
    apply (sq_le_sq₀ sqrtPos (by have a := ab.1.2.1; have b := ab.2.2.1; positivity)).mp
    nlinarith only [hs,sq_nonneg ((ab.1:ℝ)-(ab.2:ℝ))]
  have hi' := ((hi.comp_fst ν).add (hi.comp_snd ν)).div_const 2
  have h := integral_mono (char_int ρ w 1 t) hi' bound
  rw [pair_character] at h
  change _ ≤ ∫ ab, ((ab.1:ℝ)+(ab.2:ℝ))/2 ∂ν.prod ν at h
  rw [integral_div,integral_add (hi.comp_fst ν) (hi.comp_snd ν),integral_fun_fst,integral_fun_snd,
    measureReal_univ_eq_one,one_smul] at h
  simp only [sign_mean] at h
  linarith only [h]

theorem mode_tail_upper (ρ : ℝ≥0) (w : Law) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    damping ρ w n t ≤ (Real.exp (-(ρ:ℝ)*moment w 1))^2 := by
  let ν := (signLaw ρ w : Measure Factor)
  have hi := factor_int ρ w
  have bound (ab : Pair) : character n t ab ≤ (ab.1:ℝ)*(ab.2:ℝ) := by
    let V := fieldAmplitude ab.1 ab.2
    have hi : V ≤ 1 := by
      change Real.sqrt _ ≤ 1
      exact Real.sqrt_le_one.mpr (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
    have h := pow_le_pow_of_le_one (Real.sqrt_nonneg _ : 0 ≤ V) hi hn
    exact (char_le_amp n t ab).trans (h.trans_eq (Real.sq_sqrt (mul_nonneg ab.1.2.1.le ab.2.2.1.le)))
  have hi' : Integrable (fun ab : Pair => (ab.1:ℝ)*(ab.2:ℝ)) (ν.prod ν) := hi.mul_prod hi
  have h := integral_mono (char_int ρ w n t) hi' bound
  rw [pair_character] at h
  change _ ≤ ∫ ab, (ab.1:ℝ)*(ab.2:ℝ) ∂ν.prod ν at h
  rw [integral_prod_mul (fun z : Factor => (z:ℝ)) (fun z : Factor => (z:ℝ))] at h
  dsimp only [ν] at h
  simpa only [sign_mean,sq] using h

end SurveyPropagation.Fourier
