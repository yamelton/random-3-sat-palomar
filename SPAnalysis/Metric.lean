module
public import SPAnalysis.Score
import all SPAnalysis.Score
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction
@[expose] public section


noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators

namespace SurveyPropagation

/-- The entire exponential transform of a law on the bounded message
interval is determined by its natural moments. -/
theorem exponential_moment_series (x : Law) (z : ℂ) :
    HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)*(moment x n:ℂ))
      (∫ r : Message, Complex.exp (z*(r:ℝ)) ∂(x : Measure Message)) := by
  let c (n : ℕ) := z^n/(n.factorial:ℂ)
  let term (n : ℕ) (r : Message) := c n*((r:ℝ):ℂ)^n
  have hi (n : ℕ) : Integrable (term n) (x : Measure Message) := by
    unfold term
    simp_rw [← Complex.ofReal_pow]
    exact (integrable_monomial x n).ofReal.const_mul _
  have bound (n : ℕ) : (∫ r, ‖term n r‖ ∂(x : Measure Message)) ≤ ‖z‖^n/(n.factorial:ℝ) := by
    apply le_trans (integral_mono (hi n).norm (integrable_const (μ := (x : Measure Message)) (‖c n‖)) _)
    · simp [c,norm_pow]
    · intro r
      change ‖c n*((r:ℝ):ℂ)^n‖ ≤ ‖c n‖
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r.2.1 r.2.2.le)
  have hs := hasSum_integral_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun n => integral_nonneg fun r => norm_nonneg (term n r)) bound
      (NormedSpace.expSeries_div_hasSum_exp ℝ ‖z‖).summable)
  have ht (r : Message) : (∑' n, term n r) = Complex.exp (z*(r:ℝ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    convert (NormedSpace.expSeries_div_hasSum_exp ℂ (z*(r:ℝ))).tsum_eq using 1
    apply tsum_congr
    intro n
    unfold term c
    rw [mul_pow]
    ring
  have ht' (n : ℕ) : (∫ r, term n r ∂(x : Measure Message)) = c n*(moment x n:ℂ) := by
    unfold term
    simp_rw [← Complex.ofReal_pow]
    rw [integral_const_mul,integral_complex_ofReal]
    rfl
  simpa only [ht,ht',c] using hs

theorem law_eq_of_moments {x y : Law} (h : ∀ n, moment x n = moment y n) : x = y := by
  let inc : Message → ℝ := Subtype.val
  have push : (x : Measure Message).map inc = (y : Measure Message).map inc := by
    apply Measure.ext_of_charFun
    funext t
    have h₁ := (exponential_moment_series x ((t:ℂ)*I)).tsum_eq
    have h₂ := (exponential_moment_series y ((t:ℂ)*I)).tsum_eq
    simp_rw [h] at h₁
    have e := h₁.symm.trans h₂
    have comm (r : Message) : (t:ℂ)*(r:ℝ)*I=(t:ℂ)*I*(r:ℝ) := by ring
    have hm : Measurable (fun v : ℝ => Complex.exp ((t:ℂ)*v*I)) := by fun_prop
    rw [charFun_apply_real,charFun_apply_real,
      integral_map (μ := (x : Measure Message)) (show AEMeasurable inc _ from measurable_subtype_coe.aemeasurable) hm.aestronglyMeasurable,
      integral_map (μ := (y : Measure Message)) (show AEMeasurable inc _ from measurable_subtype_coe.aemeasurable) hm.aestronglyMeasurable]
    simpa only [inc,comm] using e
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hh := congrArg (fun ν : Measure ℝ => ν (inc '' s)) push
  have hmeas : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hset : inc ⁻¹' (inc '' s)=s := Set.preimage_image_eq s hmeas.injective
  simpa only [hmeas.map_apply,hset] using hh

/-- The squared distance vanishes only on the diagonal on arbitrary laws
when the positive weights are summable. -/
theorem moment_distance_zero {x y : Law} (w : ℕ → ℝ) (hpos : ∀ j, 0 < w j) (hs : Summable w) :
    (∑' j, w j*(moment x (j+1)-moment y (j+1))^2) = 0 ↔ x=y := by
  have cap (v : Law) (h : ℕ) : moment v h ≤ 1 := by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul,moment] using
      integral_mono (integrable_monomial v h) (integrable_const (μ := (v : Measure Message)) (1:ℝ))
        (fun r => pow_le_one₀ r.2.1 r.2.2.le)
  have pos (j : ℕ) : 0 ≤ w j*(moment x (j+1)-moment y (j+1))^2 := mul_nonneg (hpos _).le (sq_nonneg _)
  have summ := Summable.of_nonneg_of_le pos (fun j => mul_le_of_le_one_right (hpos j).le
    (show (moment x (j+1)-moment y (j+1))^2 ≤ 1 by
      have a := moment_nonneg x (j+1)
      have b := moment_nonneg y (j+1)
      have c := cap x (j+1)
      have d := cap y (j+1)
      nlinarith [mul_nonneg (show 0 ≤ 1+(moment x (j+1)-moment y (j+1)) by linarith)
        (show 0 ≤ 1-(moment x (j+1)-moment y (j+1)) by linarith)])) hs
  constructor
  · intro h
    apply law_eq_of_moments
    intro n
    cases n with
    | zero => simp [moment]
    | succ j =>
      have ht := summ.le_tsum j (fun i _ => pos i)
      rw [h] at ht
      have hzero := le_antisymm ht (pos j)
      have eqn := (mul_eq_zero.mp hzero).resolve_left (hpos j).ne'
      exact sub_eq_zero.mp ((sq_eq_zero_iff).mp eqn)
  · rintro rfl
    simp

end SurveyPropagation
