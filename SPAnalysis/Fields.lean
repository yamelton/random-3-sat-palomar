module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import SPAnalysis.Compound
import all SPAnalysis.Compound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Complex Set
open scoped BigOperators ENNReal NNReal ComplexConjugate

namespace SurveyPropagation

theorem poisson_tilt_complex (rate : ℝ≥0) (t : ℂ) :
    HasSum (fun n => (poissonPMFReal rate n : ℂ)*t^n) (Complex.exp ((rate:ℝ)*(t-1))) := by
  have ht : HasSum (fun n : ℕ => (((rate:ℝ):ℂ)*t)^n / (n.factorial:ℂ))
      (Complex.exp ((rate:ℝ)*t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ _
  convert ht.mul_left (Complex.exp (-(rate:ℝ))) using 1
  · ext n
    simp only [poissonPMFReal, ofReal_mul, ofReal_div, ofReal_exp, ofReal_neg, ofReal_pow,
      ofReal_natCast, mul_pow]
    ring
  · rw [← Complex.exp_add]
    congr 1
    ring

theorem signLaw_sum (rate : ℝ≥0) (w : Law) :
    (signLaw rate w : Measure Factor) = Measure.sum (fun n : ℕ =>
      ENNReal.ofReal (poissonPMFReal rate n) • (conditionalSign w n : Measure Factor)) := by
  ext s hs
  change (poissonMeasure rate).bind _ s = _
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable', Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  have hm := poissonMeasure_singleton rate n
  change (conditionalSign w n : Measure Factor) s * (poissonMeasure rate) {n} = _
  rw [show (poissonMeasure rate) {n} = ENNReal.ofReal (poissonPMFReal rate n) from hm]
  simp [Measure.smul_apply, mul_comm]

/-- Complex transform of the compound field, computed from its count
mixture and the independent warning coordinates at each count. -/
theorem compound_transform_complex (rate : ℝ≥0) (w : Law) (g : Factor → ℂ) (u : Message → ℂ)
    (hg : Measurable g) (hb : ∀ a, ‖g a‖ ≤ 1)
    (hp : ∀ (n : ℕ) (a : Fin n → Message), g (signProduct a) = ∏ i, u (a i)) :
    (∫ a, g a ∂(signLaw rate w : Measure Factor)) =
      Complex.exp ((rate:ℝ)*((∫ p, u p ∂(w : Measure Message))-1)) := by
  have hi : Integrable g (signLaw rate w : Measure Factor) :=
    (integrable_const (μ := (signLaw rate w : Measure Factor)) (1:ℝ)).mono'
      hg.aestronglyMeasurable (ae_of_all _ hb)
  rw [signLaw_sum] at hi ⊢
  rw [integral_sum_measure hi, ← (poisson_tilt_complex rate _).tsum_eq]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  have hm := (measurable_signProduct n).aemeasurable (μ := (iid n w : Measure (Fin n → Message)))
  change _ • (∫ a, g a ∂Measure.map signProduct (iid n w : Measure (Fin n → Message))) = _
  rw [integral_map hm hg.aestronglyMeasurable]
  simp_rw [hp]
  change _ • (∫ a : Fin n → Message, ∏ i, u (a i) ∂Measure.pi (fun _ => (w : Measure Message))) = _
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
  rfl

def mode (z : ℂ) (a : Factor) : ℂ := Complex.exp (z * (Real.log (a:ℝ):ℂ))
def mark (z : ℂ) (r : Message) : ℂ := Complex.exp (z * (Real.log (1-(r:ℝ)):ℂ))

@[fun_prop] theorem measurable_mode (z : ℂ) : Measurable (mode z) := by unfold mode; fun_prop

theorem norm_mode_le_one {z : ℂ} (hz : 0 ≤ z.re) (a : Factor) : ‖mode z a‖ ≤ 1 := by
  unfold mode
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos hz (Real.log_nonpos a.2.1.le a.2.2)

theorem sign_mode (rate : ℝ≥0) (w : Law) {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ a, mode z a ∂(signLaw rate w : Measure Factor)) =
      Complex.exp ((rate:ℝ)*((∫ p, mark z p ∂(w : Measure Message))-1)) := by
  apply compound_transform_complex rate w _ _ (measurable_mode _) (norm_mode_le_one hz)
  intro n a
  unfold mode mark
  change Complex.exp (z * (Real.log (∏ i, (1-(a i:ℝ))) : ℂ)) = _
  rw [Real.log_prod _ _ (fun i _ => (sub_pos.mpr (a i).2.2).ne'), Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]

/-- The two independent SP sign fields give the real, positive damping
factor used at every Fourier node. A sign and its conjugate are paired. -/
theorem fields_mode (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ ab, mode z ab.1 * conj (mode z ab.2) ∂(fields k hk α x : Measure (Factor × Factor))) =
    (Real.exp (2*(countRate k α : ℝ)*((∫ p, mark z p
      ∂(productLaw (k-1) (by omega) x : Measure Message)).re-1)) : ℂ) := by
  let w := productLaw (k-1) (by omega) x
  let rate := countRate k α
  let ν := signLaw rate w
  change (∫ ab : Factor × Factor, mode z ab.1 * conj (mode z ab.2) ∂(ν : Measure Factor).prod ν) = _
  rw [integral_prod_mul (mode z) (fun b => conj (mode z b)), integral_conj]
  change (∫ a, mode z a ∂(signLaw rate w : Measure Factor)) *
    conj (∫ a, mode z a ∂(signLaw rate w : Measure Factor)) = _
  rw [sign_mode rate w hz, ← Complex.exp_conj, ← Complex.exp_add, Complex.add_conj, Complex.ofReal_exp]
  congr 2
  simp [Complex.mul_re, rate, w]
  ring

end SurveyPropagation
