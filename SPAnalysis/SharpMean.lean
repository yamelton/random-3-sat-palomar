module
public import SPAnalysis.FieldBounds
import all SPAnalysis.FieldBounds
public import SPAnalysis.FieldModes
import all SPAnalysis.FieldModes
public import SPAnalysis.Common
import all SPAnalysis.Common
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

/-- Damping at zero frequency is a real expectation of a power of a
square root under the actual warning law. -/
theorem damping_at_zero (ρ : ℝ≥0) (w : Law) (n : ℕ) :
    damping ρ w n 0 = Real.exp (2*(ρ:ℝ)*((∫ p : Message, (Real.sqrt (1-(p:ℝ)))^n ∂(w : Measure Message))-1)) := by
  have mark_eq (p : Message) : mark (node n 0) p = ((Real.sqrt (1-(p:ℝ)))^n : ℝ) := by
    have hpos : 0 < 1-(p:ℝ) := sub_pos.mpr p.2.2
    have nr : node n 0 = ((n:ℝ)/2:ℝ) := by apply Complex.ext <;> simp [node]
    unfold mark
    rw [nr,←Complex.ofReal_mul,←Complex.ofReal_exp]
    congr 1
    rw [←Real.exp_log (Real.sqrt_pos.mpr hpos),←Real.exp_nat_mul,Real.log_sqrt hpos.le]
    congr 1; ring
  unfold damping
  simp_rw [mark_eq,integral_complex_ofReal,Complex.ofReal_re]

private theorem spread_mean_point (a b : Factor) :
    1-fieldAmplitude a b/2-((fieldAmplitude a b)^2+(fieldAmplitude a b)^3)/4 ≤
      (root a b : ℝ)+(root b a : ℝ) := by
  let v := fieldAmplitude a b
  have vpos : 0 < v := Real.sqrt_pos.mpr (mul_pos a.2.1 b.2.1)
  have vup : v ≤ 1 := by
    dsimp [v,fieldAmplitude]; simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (mul_le_one₀ a.2.2 b.2.1.le b.2.2)
  have v2 : v^2=(a:ℝ)*b := Real.sq_sqrt (mul_nonneg a.2.1.le b.2.1.le)
  have av : 2*v ≤ (a:ℝ)+b := by
    apply (sq_le_sq₀ (by positivity) (add_nonneg a.2.1.le b.2.1.le)).mp
    nlinarith only [v2,sq_nonneg ((a:ℝ)-b)]
  have nv : v*(2-v) ≤ normalizer a b := by unfold normalizer; linarith only [v2,av]
  have d : 0 < 2-v := by linarith only [vup]
  have first : (a:ℝ)*b/normalizer a b ≤ v/(2-v) := by
    apply (div_le_div_iff₀ (normalizer_pos a b) d).mpr
    rw [←v2]
    nlinarith only [mul_le_mul_of_nonneg_left nv vpos.le]
  have second : v/(2-v) ≤ v/2+(v^2+v^3)/4 := by
    apply (div_le_iff₀ d).mpr
    nlinarith only [mul_nonneg (pow_nonneg vpos.le 3) (sub_nonneg.mpr vup)]
  have eqn : (root a b : ℝ)+(root b a : ℝ)=1-(a:ℝ)*b/normalizer a b := by
    change (a:ℝ)*(1-b)/normalizer a b+(b:ℝ)*(1-a)/normalizer b a=_
    rw [show normalizer b a=normalizer a b by unfold normalizer; ring]
    field_simp [(normalizer_pos a b).ne']
    unfold normalizer
    ring
  rw [eqn]
  change 1-v/2-(v^2+v^3)/4 ≤ _
  linarith only [first,second]

/-- The first three attenuation modes give a one-sided estimate on the
true mean after an ordinary SP update. -/
theorem first_three_mean (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) :
    let D := fun n => damping (countRate k α) (productLaw (k-1) (by omega) x) n 0
    1 - D 1/2-(D 2+D 3)/4 ≤ 2*moment (update k hk α x) 1 := by
  let ν := signLaw (countRate k α) (productLaw (k-1) (by omega) x)
  let μ := (ν : Measure Factor).prod (ν : Measure Factor)
  let V (n : ℕ) (ab : Factor × Factor) := (fieldAmplitude ab.1 ab.2)^n
  let q (ab : Factor × Factor) := (root ab.1 ab.2 : ℝ)
  have iv (n : ℕ) : Integrable (V n) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (show Measurable (V n) by unfold V fieldAmplitude; fun_prop).aestronglyMeasurable
    apply ae_of_all; intro ab
    have nn : 0 ≤ fieldAmplitude ab.1 ab.2 := Real.sqrt_nonneg _
    have up : fieldAmplitude ab.1 ab.2 ≤ 1 := by
      simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg nn n)]
    exact pow_le_one₀ nn up
  have iq : Integrable q μ :=
    (integrable_const (μ := μ) (1:ℝ)).mono' (measurable_subtype_coe.comp measurable_root).aestronglyMeasurable
      (ae_of_all _ fun ab => by rw [Real.norm_eq_abs,abs_of_nonneg (root ab.1 ab.2).2.1]; exact (root ab.1 ab.2).2.2.le)
  have iswap : Integrable (fun ab : Factor × Factor => q ab.swap) μ := iq.swap
  have cmp := integral_mono (((integrable_const (μ := μ) (1:ℝ)).sub ((iv 1).div_const 2)).sub (((iv 2).add (iv 3)).div_const 4))
    (iq.add iswap) (fun ab => by simpa only [Pi.sub_apply,Pi.add_apply,V,pow_one,q] using spread_mean_point ab.1 ab.2)
  change (∫ ab, 1-V 1 ab/2-(V 2 ab+V 3 ab)/4 ∂μ) ≤ (∫ ab, q ab+q ab.swap ∂μ) at cmp
  have aone : Integrable (fun ab => 1-V 1 ab/2) μ := (integrable_const (1:ℝ)).sub ((iv 1).div_const 2)
  have atwo : Integrable (fun ab => (V 2 ab+V 3 ab)/4) μ := ((iv 2).add (iv 3)).div_const 4
  rw [integral_sub aone atwo,integral_sub (integrable_const (1:ℝ)) ((iv 1).div_const 2),
    integral_div,integral_div,integral_add (iv 2) (iv 3),integral_add iq iswap,
    integral_const,measureReal_univ_eq_one,one_smul] at cmp
  have ham (n : ℕ) : (∫ ab, V n ab ∂μ) = damping (countRate k α) (productLaw (k-1) (by omega) x) n 0 :=
    amplitude_transform k hk α x n
  rw [ham,ham,ham] at cmp
  dsimp only [μ] at cmp
  rw [integral_prod_swap] at cmp
  have hq : (∫ ab, q ab ∂(ν : Measure Factor).prod ν) = moment (update k hk α x) 1 := by
    simp only [moment,update,ProbabilityMeasure.toMeasure_map,pow_one,integral_map measurable_root.aemeasurable measurable_subtype_coe.aestronglyMeasurable]
    rfl
  dsimp only
  rw [hq] at cmp
  linarith only [cmp]

end SurveyPropagation.Fourier

