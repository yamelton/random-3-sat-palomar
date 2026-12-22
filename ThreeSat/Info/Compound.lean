module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Info.Product
import all ThreeSat.Info.Product
@[expose] public section


/-!
Expectations of multiplicative functions of a compound Poisson law.
The test may be unbounded. We need this for inverse gap moments.
-/

open MeasureTheory ProbabilityTheory Set Real ThreeSat.Stability ThreeSat.Tree
open scoped NNReal ENNReal
noncomputable section

namespace ThreeSat.Info

theorem poisson_power (r : ℝ≥0) (a : ℝ) :
    HasSum (fun n => poissonPMFReal r n * a^n) (exp (r*(a-1))) := by
  rw [show (r:ℝ)*(a-1) = -(r:ℝ)+r*a by ring,exp_add,exp_eq_exp_ℝ]
  apply ((NormedSpace.expSeries_div_hasSum_exp ℝ ((r:ℝ)*a)).mul_left
    (NormedSpace.exp ℝ (-(r:ℝ)))).congr_fun
  intro n
  rw [poissonPMFReal,Real.exp_eq_exp_ℝ,mul_pow]
  ring

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem iid_copies {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℝ} {f : Ω → ℝ}
    (h : Mean μ f a) (n : ℕ) :
    Mean (copies μ n) (fun v => ∏ i, f (v i)) (a^n) := by
  refine ⟨Integrable.fintype_prod (f := fun _ : Fin n => f) (fun _ => h.integrable),?_⟩
  rw [copies,integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
  simp [h.eq]

theorem sum_laws {g : Γ → ℝ} (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
    (r : ℝ≥0) {μ : ℕ → Measure Γ} {a : ℝ} (h : ∀ n : ℕ, Mean (μ n) g (a^n)) :
    Integrable g (Measure.sum (fun n => poissonMeasure r {n} • μ n)) := by
  have he (n : ℕ) : ∫⁻ y, ENNReal.ofReal (g y) ∂(poissonMeasure r {n} • μ n) =
      ENNReal.ofReal (poissonPMFReal r n*a^n) := by
    rw [lintegral_smul_measure,poissonMeasure_singleton,smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (h n).integrable (ae_of_all _ hn),
      (h n).eq,poissonPMFReal,ENNReal.ofReal_mul (by positivity)]
  have hp (n) : 0 ≤ poissonPMFReal r n * a ^ n :=
    mul_nonneg (by rw [poissonPMFReal]; positivity) ((h n).nonneg hn)
  refine ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr ?_⟩
  rw [lintegral_sum_measure]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp (poisson_power r a).summable]
  exact ENNReal.ofReal_lt_top

theorem compound_mean {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {a : ℝ}
    (h : Mean μ f a) (r : ℝ≥0) {T : Output Ω Γ} (ht : ∀ n, Measurable (T n))
    {g : Γ → ℝ} (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
    (he : ∀ n (v : Fin n → Ω), g (T n v) = ∏ i, f (v i)) :
    Mean (mix r μ T) g (exp (r*(a-1))) := by
  have hi : Integrable g (mix r μ T) := by
    rw [mix_sum]
    apply sum_laws hg hn r (a := a)
    intro n
    have hc : Mean (copies μ n) (g ∘ T n) (a^n) :=
      (iid_copies h n).congr (fun v => (he n v).symm)
    exact ⟨(integrable_map_measure hg.aestronglyMeasurable
      (ht n).aemeasurable).mpr hc.integrable,
      (integral_map (ht n).aemeasurable hg.aestronglyMeasurable).trans hc.eq⟩
  exact ⟨hi,by rw [Path.compound r μ ht hg hi he,h.eq]⟩

end ThreeSat.Info
