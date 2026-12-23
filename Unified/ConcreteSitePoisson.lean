module
public import Unified.ConcreteSiteBatch
import all Unified.ConcreteSiteBatch
@[expose] public section


/-! Poisson mixing of arbitrary independent batches, with a proof of
log integrability from the exact first moment of the Poisson law. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal

theorem pmf_nn {q : ℝ} (h : 0 ≤ q) (i : ℕ) : 0 ≤ pmf q i := by
  unfold pmf
  positivity

theorem first_count (q : ℝ) : HasSum (fun n => pmf q n * (n:ℝ)) q := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  have h := (pmf_sum q).mul_left q
  rw [mul_one] at h
  refine h.congr_fun fun n => ?_
  rw [pmf,pmf,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

namespace Batch
variable (A : Batch) {q : ℝ} (hq : 0 ≤ q)

def weightedLaw (q : ℝ) (i : ℕ) : Measure Square :=
  ENNReal.ofReal (pmf q i) • ((A.copies i).law : Measure Square)

def mixLaw (q : ℝ) : Measure Square := Measure.sum (A.weightedLaw q)

include hq in
theorem mix_prob : IsProbabilityMeasure (A.mixLaw q) := by
  constructor
  rw [mixLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [weightedLaw,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (pmf_nn hq) (pmf_sum q).summable,(pmf_sum q).tsum_eq]
  simp

include hq in
theorem mix_finite : Integrable loss (A.mixLaw q) := by
  refine ⟨loss_m.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall loss_nn)).mpr ?_⟩
  have e (i : ℕ) : (∫⁻ z, ENNReal.ofReal (loss z) ∂A.weightedLaw q i) =
      ENNReal.ofReal (pmf q i * i * A.logMean) := by
    rw [weightedLaw, ← ofReal_integral_eq_lintegral_ofReal
      ((A.copies i).finite.smul_measure ENNReal.ofReal_ne_top) (Eventually.of_forall loss_nn),
      integral_smul_measure, ENNReal.toReal_ofReal (pmf_nn hq _), smul_eq_mul, mul_assoc]
    exact congrArg (fun x => ENNReal.ofReal (pmf q i * x)) (A.copies_logMean i)
  have ha : 0 ≤ A.logMean := integral_nonneg loss_nn
  rw [mixLaw,lintegral_sum_measure]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (mul_nonneg (pmf_nn hq _) (Nat.cast_nonneg _)) ha)
    ((first_count q).mul_right A.logMean).summable]
  exact ENNReal.ofReal_lt_top

def poisson : Batch where
  law := ⟨A.mixLaw q, A.mix_prob hq⟩
  symm := by
    change (A.mixLaw q).map Prod.swap = A.mixLaw q
    rw [mixLaw, Measure.map_sum measurable_swap.aemeasurable]
    simp only [weightedLaw, Measure.map_smul _ measurable_swap.aemeasurable, Batch.symm]
    rfl
  safe := by
    apply Measure.ae_sum_iff.mpr
    intro i
    exact Measure.ae_smul_measure (A.copies i).safe _
  finite := A.mix_finite hq

theorem poisson_integral {f : Square → ℝ}
    (hi : Integrable f ((A.poisson hq).law : Measure Square)) :
    HasSum (fun n => pmf q n * ∫ z, f z ∂((A.copies n).law : Measure Square))
      (∫ z, f z ∂((A.poisson hq).law : Measure Square)) := by
  change Integrable f (Measure.sum (A.weightedLaw q)) at hi
  refine (hasSum_integral_measure hi).congr_fun fun n => ?_
  rw [weightedLaw,integral_smul_measure,ENNReal.toReal_ofReal (pmf_nn hq _),smul_eq_mul]

theorem poisson_logMean : (A.poisson hq).logMean = q * A.logMean := by
  have h := A.poisson_integral hq (A.poisson hq).finite
  refine h.unique (((first_count q).mul_right A.logMean).congr_fun fun i => ?_)
  rw [mul_assoc, ← copies_logMean]
  rfl

theorem poisson_moment (n l : ℕ) :
    (A.poisson hq).moment n l = Real.exp (q * (A.moment n l - 1)) := by
  have hc : Continuous (fun z : Square => (z.2:ℝ)^n * (z.1:ℝ)^l) := by fun_prop
  have h := A.poisson_integral hq
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine h.unique ((pmf_moment ..).congr_fun fun i => ?_)
  rw [← copies_moment]
  rfl

theorem poisson_mean :
    (A.poisson hq).bg.mean = ∑' i, pmf q i * (A.copies i).bg.mean := by
  simp_rw [mean_eq]
  exact (A.poisson_integral hq (A.poisson hq).cost_int).tsum_eq.symm

def outputTest (n : ℕ) (z : Square) := (u (flipPair z) : ℝ)^(n+1)

theorem outputTest_int (n : ℕ) : Integrable (outputTest n) (A.law : Measure Square) := by
  refine (integrable_const 1).mono'
    (((measurable_subtype_coe.comp (u_m.comp flipPair_meas)).pow_const _).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [outputTest,Real.norm_of_nonneg (pow_nonneg (u (flipPair z)).2.1 _)]
  exact pow_le_one₀ (u (flipPair z)).2.1 (u (flipPair z)).2.2

theorem output_moment (n : ℕ) :
    moments A.bg.output.val n = ∫ z, outputTest n z ∂(A.law : Measure Square) := by
  change moments (((A.law : Measure Square).map flipPair).map u) n = _
  erw [Measure.map_map u_m flipPair_meas, moments, integral_map
    (u_m.comp flipPair_meas).aemeasurable (continuous_subtype_val.pow _).aestronglyMeasurable]
  rfl

theorem poisson_output (n : ℕ) :
    moments (A.poisson hq).bg.output.val n =
      ∑' i, pmf q i * moments (A.copies i).bg.output.val n := by
  simp_rw [output_moment]
  exact (A.poisson_integral hq ((A.poisson hq).outputTest_int n)).tsum_eq.symm

end Batch
end Unified.ConcreteSite
