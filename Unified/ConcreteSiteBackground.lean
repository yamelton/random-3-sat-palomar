module
public import Unified.ConcreteSiteInsert
import all Unified.ConcreteSiteInsert
@[expose] public section


/-! The canonical Poisson background for every intensity, with no free
choice of a row law. Its mixed survival moments factor, so the two signs are
independent. Equality of all mixed moments also removes the padding rate. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal

def process (w : Intensity) : Batch :=
  let h := (common_fits w w).1
  (mark h).poisson h.pos.le

def background (w : Intensity) := (process w).bg

variable (w : Intensity)

theorem process_moment (n l : ℕ) :
    (process w).moment n l = Real.exp (exponent w n + exponent w l) := by
  unfold process
  rw [Batch.poisson_moment,mark_moment]

theorem process_eq {q : ℝ} (h : Fits w q) :
    process w = (mark h).poisson h.pos.le := by
  apply Batch.ext_moment
  intro n l
  rw [process_moment,Batch.poisson_moment,mark_moment]

theorem process_logMean :
    (process w).logMean = ∫ p, L p ∂w.val := by
  have h := (common_fits w w).1
  rw [process_eq w h,Batch.poisson_logMean,mark_log,← mul_assoc,
    mul_one_div_cancel h.pos.ne',one_mul]

theorem background_log :
    (∫ z, L z.2 ∂(background w).μ) = ∫ p, L p ∂w.val := by
  have hm : Measurable (fun z : Square => L z.2) := by unfold L; fun_prop
  rw [← process_logMean]
  change (∫ z, L z.2 ∂((process w).law : Measure Square).map flipPair) = _
  rw [integral_map flipPair_meas.aemeasurable hm.aestronglyMeasurable]
  simp only [Batch.logMean,loss,L,flipPair,flipUnit,sub_sub_cancel]

theorem site_le :
    (background w).mean ≤ ∫ p, L p ∂w.val := by
  rw [← background_log]
  apply integral_mono_ae (background w).site_integrable (background w).finite
  filter_upwards [(background w).safe] with z h
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr h)
    (sub_le_sub_left (mul_le_of_le_one_left z.2.2.1 z.1.2.2) 1))

theorem output_le :
    (∫ x, L x ∂(background w).output.val) ≤ ∫ p, L p ∂w.val := by
  have hm : Measurable L := by unfold L; fun_prop
  have hi := (background w).output_integrable
  rw [integrable_map_measure hm.aestronglyMeasurable u_m.aemeasurable] at hi
  change (∫ x, L x ∂(background w).μ.map u) ≤ _
  rw [integral_map u_m.aemeasurable hm.aestronglyMeasurable,← background_log]
  apply integral_mono_ae hi (background w).finite
  filter_upwards [(background w).safe] with z h
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr h)
    (sub_le_sub_left (Background.limits z h).2.2 1))

def survival (w : Intensity) : ProbabilityMeasure I :=
  (process w).law.map measurable_fst.aemeasurable

def row (w : Intensity) : ProbabilityMeasure I :=
  (survival w).map flipUnit_meas.aemeasurable

theorem survival_moment (n : ℕ) :
    (∫ x, (x:ℝ)^n ∂(survival w : Measure I)) = Real.exp (exponent w n) := by
  have e := process_moment w 0 n
  rw [Batch.moment, mixedMoment,exponent_zero,zero_add] at e
  rw [survival,ProbabilityMeasure.toMeasure_map,integral_map measurable_fst.aemeasurable
    (continuous_subtype_val.pow n).aestronglyMeasurable]
  simpa only [pow_zero,one_mul] using e

theorem independent_of_moments (m : Measure I) [IsProbabilityMeasure m]
    (he : ∀ n : ℕ, (∫ x, (x:ℝ)^n ∂m) = Real.exp (exponent w n)) :
    ((process w).law : Measure Square) = m.prod m := by
  apply eq_of_all_mixedMoment
  intro n l
  change (process w).moment n l = _
  rw [process_moment,Real.exp_add,mixedMoment,mul_comm]
  trans ∫ z : Square, (z.1:ℝ)^l * (z.2:ℝ)^n ∂m.prod m
  · rw [integral_prod_mul (fun x : I => (x:ℝ)^l) (fun x : I => (x:ℝ)^n),he,he]
  · exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem independent :
    (background w).μ = (row w : Measure I).prod (row w : Measure I) := by
  change ((process w).law : Measure Square).map flipPair = _
  rw [independent_of_moments w _ (survival_moment w),row,
    ProbabilityMeasure.toMeasure_map,Measure.map_prod_map _ _ flipUnit_meas flipUnit_meas]
  rfl

theorem row_moment (n : ℕ) :
    (∫ x, (1-(x:ℝ))^n ∂(row w : Measure I)) = Real.exp (exponent w n) := by
  have hc : Continuous (fun x : I => (1-(x:ℝ))^n) := by fun_prop
  rw [row,ProbabilityMeasure.toMeasure_map,integral_map flipUnit_meas.aemeasurable
    hc.aestronglyMeasurable]
  simpa only [flipUnit,sub_sub_cancel] using survival_moment w n

def signs (w : Intensity) : SignLaw (background w) w where
  row := row w
  independent := independent w
  rate := common w w / 2
  pos := half_pos (common_fits w w).1.pos
  survival := by
    have e := row_moment w 1
    rw [exponent_one] at e
    simp only [pow_one] at e
    rw [e,(pmf_moment ..).tsum_eq]
    congr 1
    have h := (common_fits w w).1.pos
    field_simp
    ring

theorem positive : 0 < (background w).mean ↔ w.val ≠ 0 := (signs w).positive

theorem mean_series {q : ℝ} (h : Fits w q) :
    (background w).mean = ∑' i, pmf q i * ((mark h).copies i).bg.mean := by
  rw [background,process_eq w h,Batch.poisson_mean]

theorem output_series {q : ℝ} (h : Fits w q) (n : ℕ) :
    moments (background w).output.val n =
      ∑' i, pmf q i * moments ((mark h).copies i).bg.output.val n := by
  rw [background,process_eq w h,Batch.poisson_output]

end Unified.ConcreteSite
