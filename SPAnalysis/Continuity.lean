module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import SPAnalysis.Fields
import all SPAnalysis.Fields
public import SPAnalysis.Metric
import all SPAnalysis.Metric
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology BoundedContinuousFunction NNReal

namespace SurveyPropagation

theorem bounded_test_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X →ᵇ ℝ) : Continuous (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_id (x := 𝓝 x))) f

theorem moment_continuous (h : ℕ) : Continuous (fun x : Law => moment x h) := by
  let f : Message →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun r : Message => (r:ℝ)^h) (by fun_prop) 1
    (fun r => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg r.2.1 _)]; exact pow_le_one₀ r.2.1 r.2.2.le)
  exact bounded_test_continuous f

private theorem iid_continuous (n : ℕ) : Continuous (iid (X := Message) n) :=
  (ProbabilityMeasure.continuous_pi (α := fun _ : Fin n => Message)).comp (continuous_pi fun _ => continuous_id)

theorem productLaw_continuous (n : ℕ) (hn : 0 < n) : Continuous (productLaw n hn) := by
  have hf : Continuous (leafProduct hn) := by
    apply Continuous.subtype_mk
    change Continuous (fun y : Fin n → Message => ∏ i, (y i:ℝ))
    fun_prop
  exact (ProbabilityMeasure.continuous_map hf).comp (iid_continuous n)

private theorem conditional_continuous (d : ℕ) : Continuous (fun w : Law => conditionalSign w d) := by
  have hf : Continuous (@signProduct d) := by
    apply Continuous.subtype_mk
    change Continuous (fun y : Fin d → Message => ∏ i, (1-(y i:ℝ)))
    fun_prop
  exact (ProbabilityMeasure.continuous_map hf).comp (iid_continuous d)

/-- Joint weak continuity in the Poisson rate and in the warning law.
On a bounded rate interval the exponential series gives a common majorant. -/
theorem signLaw_joint_continuous : Continuous (fun z : ℝ≥0 × Law => signLaw z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let E (v : ℝ≥0 × Law) := ∫ a, f a ∂(signLaw v.1 v.2 : Measure Factor)
  let g (n : ℕ) (v : ℝ≥0 × Law) := poissonPMFReal v.1 n * (∫ a, f a ∂(conditionalSign v.2 n : Measure Factor))
  have identity (v : ℝ≥0 × Law) : E v = ∑' n, g n v := by
    have hi : Integrable f (signLaw v.1 v.2 : Measure Factor) :=
      (integrable_const (μ := (signLaw v.1 v.2 : Measure Factor)) ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
    unfold E
    rw [signLaw_sum] at hi ⊢
    rw [integral_sum_measure hi]
    apply tsum_congr
    intro n
    rw [integral_smul_measure,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
    rfl
  let B : ℝ := (z.1:ℝ)+1
  let S := {v : ℝ≥0 × Law | (v.1:ℝ) < B}
  have hz : z ∈ S := by change (z.1:ℝ) < (z.1:ℝ)+1; linarith
  have hS : IsOpen S := isOpen_lt (NNReal.continuous_coe.comp continuous_fst) continuous_const
  have cg (n : ℕ) : Continuous (g n) := by
    apply Continuous.mul _ (((bounded_test_continuous f).comp (conditional_continuous n)).comp continuous_snd)
    unfold poissonPMFReal
    fun_prop
  have hs : Summable (fun n : ℕ => (B^n/(n.factorial:ℝ))*‖f‖) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ B).summable.mul_right _
  have bound (n : ℕ) (v : ℝ≥0 × Law) (hv : v ∈ S) : ‖g n v‖ ≤ (B^n/(n.factorial:ℝ))*‖f‖ := by
    change ‖poissonPMFReal v.1 n * _‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg poissonPMFReal_nonneg]
    have pm : poissonPMFReal v.1 n ≤ B^n/(n.factorial:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (mul_le_of_le_one_left (pow_nonneg v.1.coe_nonneg n) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr v.1.coe_nonneg))).trans
      exact pow_le_pow_left₀ v.1.coe_nonneg (le_of_lt hv) _
    apply mul_le_mul pm _ (norm_nonneg _) (div_nonneg (pow_nonneg (v.1.coe_nonneg.trans (le_of_lt hv)) _) (by positivity))
    apply (norm_integral_le_integral_norm _).trans
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono_of_nonneg
      (ae_of_all _ (fun a : Factor => norm_nonneg (f a))) (integrable_const (μ := (conditionalSign v.2 n : Measure Factor)) ‖f‖)
      (ae_of_all _ f.norm_coe_le_norm)
  have cont := ((continuousOn_tsum (fun n => (cg n).continuousOn) hs bound) z hz).continuousAt (hS.mem_nhds hz)
  change Tendsto E (𝓝 z) (𝓝 (E z))
  simpa only [funext identity] using cont

theorem signLaw_continuous (rate : ℝ≥0) : Continuous (signLaw rate) := by
  have c : Continuous (fun x : Law => (rate,x)) := continuous_const.prodMk continuous_id
  have result := Continuous.comp (f := fun x : Law => (rate,x)) (g := fun z : ℝ≥0 × Law => signLaw z.1 z.2) signLaw_joint_continuous c
  exact result

theorem update_joint_continuous (k : ℕ) (hk : 2 < k) :
    Continuous (fun z : ℝ≥0 × Law => update k hk z.1 z.2) := by
  have hf : Continuous (fun ab : Factor × Factor => root ab.1 ab.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun ab : Factor × Factor => (ab.1:ℝ)*(1-(ab.2:ℝ))/normalizer ab.1 ab.2)
    apply Continuous.div (by fun_prop)
    · unfold normalizer; fun_prop
    · exact fun ab => (normalizer_pos ab.1 ab.2).ne'
  have cr : Continuous (fun z : ℝ≥0 × Law => countRate k z.1) := by unfold countRate; fun_prop
  have h := signLaw_joint_continuous.comp (cr.prodMk ((productLaw_continuous (k-1) (by omega : 0 < k-1)).comp continuous_snd))
  exact (ProbabilityMeasure.continuous_map hf).comp (ProbabilityMeasure.continuous_prod.comp (h.prodMk h))

theorem update_continuous (k : ℕ) (hk : 2 < k) (α : ℝ≥0) : Continuous (update k hk α) := by
  have c : Continuous (fun x : Law => (α,x)) := continuous_const.prodMk continuous_id
  have result := Continuous.comp (f := fun x : Law => (α,x)) (g := fun z : ℝ≥0 × Law => update k hk z.1 z.2) (update_joint_continuous k hk) c
  exact result

end SurveyPropagation
