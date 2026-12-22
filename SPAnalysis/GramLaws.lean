module
public import SPAnalysis.DoubleSite
import all SPAnalysis.DoubleSite
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate NNReal

namespace SurveyPropagation.Fourier

def ground (p y : Message) (n : ℕ) (t : ℝ) : ℝ := density n t*feature n t p*feature n t y

theorem feature_nonpos (n : ℕ) (t : ℝ) (p : Message) : feature n t p ≤ 0 := by
  let c : Factor := ⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩
  have h := (Complex.re_le_norm (mode (node n t) c)).trans (norm_mode_le_one (by dsimp [node]; positivity) c)
  exact sub_nonpos.mpr h

theorem ground_nonneg (p y : Message) (n : ℕ) (t : ℝ) : 0 ≤ ground p y n t := by
  unfold ground
  rw [mul_assoc]
  exact mul_nonneg (density_nonneg _ _) (mul_nonneg_of_nonpos_of_nonpos (feature_nonpos _ _ _) (feature_nonpos _ _ _))

theorem ground_integrable (p y : Message) (n : ℕ) : Integrable (ground p y n) := by
  let one : Factor := ⟨1,by norm_num,by norm_num⟩
  simpa [ground,gramIntegrand,character,mode,one] using gram_integrable p y n (one,one)

theorem pair_character (ρ : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) :
    (∫ z, character n t z ∂(Response.pairLaw ρ w : Measure Pair)) = damping ρ w n t := by
  let ξ := node n t
  let ν := signLaw ρ w
  let F (ab : Pair) := mode ξ ab.1*conj (mode ξ ab.2)
  have pos : 0 ≤ ξ.re := by dsimp [ξ,node]; positivity
  have fi : Integrable F (Response.pairLaw ρ w : Measure Pair) := by
    apply (integrable_const (μ := (Response.pairLaw ρ w : Measure Pair)) (1:ℝ)).mono' (show Measurable F by unfold F mode; fun_prop).aestronglyMeasurable
    apply ae_of_all
    intro ab
    dsimp only [F]; rw [norm_mul,norm_conj]
    exact mul_le_one₀ (norm_mode_le_one pos ab.1) (norm_nonneg _) (norm_mode_le_one pos ab.2)
  have cval : (∫ ab, F ab ∂(Response.pairLaw ρ w : Measure Pair)) = (damping ρ w n t:ℂ) := by
    change (∫ ab : Pair, mode ξ ab.1*conj (mode ξ ab.2) ∂(ν : Measure Factor).prod ν)=_
    rw [integral_prod_mul (mode ξ) (fun b => conj (mode ξ b)),integral_conj]
    change (∫ a, mode ξ a ∂(signLaw ρ w : Measure Factor))*conj (∫ a, mode ξ a ∂(signLaw ρ w : Measure Factor))=_
    unfold damping
    rw [sign_mode ρ w pos,←Complex.exp_conj,←Complex.exp_add,Complex.add_conj,Complex.ofReal_exp]
    congr 2
    simp [Complex.mul_re,ξ]; ring
  change (∫ ab, (F ab).re ∂(Response.pairLaw ρ w : Measure Pair))=_
  have re : (∫ ab, (F ab).re ∂(Response.pairLaw ρ w : Measure Pair))=(∫ ab, F ab ∂(Response.pairLaw ρ w : Measure Pair)).re := integral_re fi
  rw [re,cval,Complex.ofReal_re]

theorem gram_average (ρ : ℝ≥0) (w : Law) (p y : Message) :
    HasSum (fun n => ∫ t : ℝ, ground p y n t*damping ρ w n t)
      (∫ z, delta p (delta y (fun ab => siteCost ab.1 ab.2)) z ∂(Response.pairLaw ρ w : Measure Pair)) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let F (n : ℕ) (z : Pair) (t : ℝ) := ground p y n t*character n t z
  have reorder (n : ℕ) (t : ℝ) (z : Pair) : F n z t=gramIntegrand p y n t z := by
    unfold F ground gramIntegrand; ring
  have bound (n : ℕ) (z : Pair) (t : ℝ) : ‖F n z t‖ ≤ ground p y n t := by
    dsimp only [F]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ground_nonneg _ _ _ _)]
    exact mul_le_of_le_one_right (ground_nonneg _ _ _ _) (char_bound _ _ _)
  have ji (n : ℕ) : Integrable (Function.uncurry (F n)) (μ.prod volume) := by
    have gi := (ground_integrable p y n).comp_snd μ
    have mc : Measurable (fun z : Pair × ℝ => character n z.2 z.1) := by
      simp only [character,pair_mode_real,fieldAmplitude,fieldDifference]; fun_prop
    exact gi.mono' (gi.aestronglyMeasurable.mul mc.aestronglyMeasurable) (ae_of_all _ fun z => bound n z.1 z.2)
  have inn (n : ℕ) : Integrable (fun z => ∫ t : ℝ, F n z t) μ := (ji n).integral_prod_left
  have hs (z : Pair) : HasSum (fun n => ∫ t : ℝ, F n z t)
      (delta p (delta y (fun ab => siteCost ab.1 ab.2)) z) := by simpa only [reorder] using double_site p y z
  have cmp (n : ℕ) : (∫ z, ‖∫ t : ℝ, F n z t‖ ∂μ) ≤ ∫ t, ground p y n t := by
    have pt (z : Pair) : ‖∫ t : ℝ, F n z t‖ ≤ ∫ t, ground p y n t :=
      norm_integral_le_of_norm_le (ground_integrable p y n) (ae_of_all _ (bound n z))
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono (inn n).norm (integrable_const (μ := μ) _) pt
  have sumG : Summable (fun n => ∫ t, ground p y n t) := (at_origin_series p y).summable
  have sn := Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => norm_nonneg (∫ t : ℝ, F n z t)) cmp sumG
  have lifted := hasSum_integral_of_summable_integral_norm inn sn
  simp_rw [fun z => (hs z).tsum_eq] at lifted
  apply lifted.congr_fun
  intro n
  rw [integral_integral_swap (ji n)]
  have each (t : ℝ) : (∫ z, F n z t ∂μ) = ground p y n t*damping ρ w n t := by
    rw [show (fun z => F n z t)=(fun z => ground p y n t*character n t z) from rfl,integral_const_mul,pair_character]
  simp_rw [each]

end SurveyPropagation.Fourier
