module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import SPAnalysis.Moments
import all SPAnalysis.Moments
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SurveyPropagation

theorem poisson_tilt (rate : ℝ≥0) (t : ℝ) :
    HasSum (fun n => poissonPMFReal rate n * t^n) (Real.exp ((rate:ℝ)*(t-1))) := by
  have ht : HasSum (fun n : ℕ => ((rate:ℝ)*t)^n / (n.factorial:ℝ)) (Real.exp ((rate:ℝ)*t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  convert ht.mul_left (Real.exp (-(rate:ℝ))) using 1
  · ext n
    simp only [poissonPMFReal, mul_pow]
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

theorem conditional_transform {g : Factor → ℝ} {u : Message → ℝ} (hg : Measurable g)
    (hp : ∀ (n : ℕ) (a : Fin n → Message), g (signProduct a) = ∏ i, u (a i))
    (w : Law) (hu : Integrable u (w : Measure Message)) (n : ℕ) :
    Integrable g (conditionalSign w n : Measure Factor) ∧
    (∫ a, g a ∂(conditionalSign w n : Measure Factor)) = (∫ p, u p ∂(w : Measure Message))^n := by
  have hm := (measurable_signProduct n).aemeasurable (μ := (iid n w : Measure (Fin n → Message)))
  change Integrable g (Measure.map signProduct (iid n w : Measure (Fin n → Message))) ∧ _
  constructor
  · rw [integrable_map_measure hg.aestronglyMeasurable hm]
    change Integrable (fun a : Fin n → Message => g (signProduct a)) (Measure.pi (fun _ => (w : Measure Message)))
    simp_rw [hp]
    exact Integrable.fintype_prod (fun _ => hu)
  · change (∫ a, g a ∂(Measure.map signProduct (iid n w : Measure (Fin n → Message)))) = _
    rw [integral_map hm hg.aestronglyMeasurable]
    simp_rw [hp]
    simpa only [Fintype.card_fin] using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := (w : Measure Message)) u)

/-- Compound-Poisson product transform for nonnegative marks, including
unbounded integrable marks such as the reciprocal warning factor. -/
theorem compound_transform (rate : ℝ≥0) (w : Law) (g : Factor → ℝ) (u : Message → ℝ)
    (hg : Measurable g) (hg₀ : ∀ a, 0 ≤ g a) (hu : Integrable u (w : Measure Message))
    (hu₀ : ∀ p, 0 ≤ u p) (hp : ∀ (n : ℕ) (a : Fin n → Message), g (signProduct a) = ∏ i, u (a i)) :
    Integrable g (signLaw rate w : Measure Factor) ∧
      (∫ a, g a ∂(signLaw rate w : Measure Factor)) =
        Real.exp ((rate:ℝ)*((∫ p, u p ∂(w : Measure Message))-1)) := by
  let t := ∫ p, u p ∂(w : Measure Message)
  have ht : 0 ≤ t := integral_nonneg hu₀
  have cond (n : ℕ) := conditional_transform hg hp w hu n
  have mass (n : ℕ) : (poissonMeasure rate) {n} = ENNReal.ofReal (poissonPMFReal rate n) :=
    poissonMeasure_singleton rate n
  have val (n : ℕ) : ∫⁻ a, ENNReal.ofReal (g a) ∂(conditionalSign w n : Measure Factor) =
      ENNReal.ofReal (t^n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (cond n).1 (ae_of_all _ hg₀), (cond n).2]
  have mix : ∫⁻ a, ENNReal.ofReal (g a) ∂(signLaw rate w : Measure Factor) =
      ENNReal.ofReal (Real.exp ((rate:ℝ)*(t-1))) := by
    change (∫⁻ a, _ ∂((poissonMeasure rate).bind (fun d => (conditionalSign w d : Measure Factor)))) = _
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable hg.ennreal_ofReal.aemeasurable]
    rw [lintegral_countable']
    simp_rw [val, mass]
    rw [← (poisson_tilt rate t).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg poissonPMFReal_nonneg (pow_nonneg ht n)) (poisson_tilt rate t).summable]
    exact tsum_congr fun n => by rw [ENNReal.ofReal_mul poissonPMFReal_nonneg, mul_comm]
  have hInt : Integrable g (signLaw rate w : Measure Factor) :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg₀)).2 (mix ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hg₀)] at mix
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg₀) (Real.exp_nonneg _)).mp mix

theorem sign_mean (rate : ℝ≥0) (w : Law) :
    (∫ a : Factor, (a:ℝ) ∂(signLaw rate w : Measure Factor)) =
      Real.exp (-(rate:ℝ)*moment w 1) := by
  have hu : Integrable (fun p : Message => 1-(p:ℝ)) (w : Measure Message) :=
    (integrable_const 1).sub (by simpa using integrable_monomial w 1)
  have h := (compound_transform rate w (fun a => (a:ℝ)) (fun p => 1-(p:ℝ))
    measurable_subtype_coe (fun a => a.2.1.le) hu (fun p => (sub_pos.mpr p.2.2).le) (fun _ _ => rfl)).2
  rw [integral_sub (integrable_const 1) (by simpa using integrable_monomial w 1)] at h
  simpa [moment, mul_neg] using h

theorem sign_inverse (rate : ℝ≥0) (w : Law) (hw : finiteInverse w) :
    Integrable (fun a : Factor => (a:ℝ)⁻¹) (signLaw rate w : Measure Factor) ∧
    (∫ a : Factor, (a:ℝ)⁻¹ ∂(signLaw rate w : Measure Factor)) =
      Real.exp ((rate:ℝ)*(inverseMoment w-1)) := by
  apply compound_transform rate w _ (fun p => (1-(p:ℝ))⁻¹) (by fun_prop)
    (fun a => inv_nonneg.mpr a.2.1.le) hw (fun p => inv_nonneg.mpr (sub_pos.mpr p.2.2).le)
  intro n a
  exact (Finset.prod_inv_distrib (s := Finset.univ) (fun i => 1-(a i:ℝ))).symm

end SurveyPropagation
