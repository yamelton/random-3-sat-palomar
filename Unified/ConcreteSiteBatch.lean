module
public import MeasurePort
public import Unified.SitePositive
import all Unified.SitePositive
public import Unified.SpectralCounts
import all Unified.SpectralCounts
@[expose] public section


/-! Finite lists are represented by their pair of survival products.
The order of insertions disappears by determinacy of the mixed moments.
Only a first logarithmic moment is imposed. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal

def loss (z : Square) := -Real.log (z.2 : ℝ)
@[fun_prop] theorem loss_m : Measurable loss := by unfold loss; fun_prop

theorem loss_nn (z : Square) : 0 ≤ loss z :=
  neg_nonneg.mpr (Real.log_nonpos z.2.2.1 z.2.2.2)

structure Batch where
  law : Law
  symm : (law : Measure Square).map Prod.swap = law
  safe : ∀ᵐ z ∂(law : Measure Square), 0 < (z.2 : ℝ)
  finite : Integrable loss (law : Measure Square)

namespace Batch
variable (A B : Batch)

theorem left_safe : ∀ᵐ z ∂(A.law : Measure Square), 0 < (z.1 : ℝ) := by
  have h := A.safe
  rw [← A.symm, ae_map_iff (p := fun z : Square => 0 < (z.2 : ℝ)) measurable_swap.aemeasurable
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd))] at h
  exact h

theorem left_finite : Integrable (fun z => -Real.log (z.1 : ℝ)) (A.law : Measure Square) := by
  have h := A.finite
  rw [← A.symm, integrable_map_measure loss_m.aestronglyMeasurable
    measurable_swap.aemeasurable] at h
  exact h

def bg : Background where
  μ := (A.law : Measure Square).map flipPair
  prob := Measure.isProbabilityMeasure_map flipPair_meas.aemeasurable
  safe := by
    rw [ae_map_iff (p := fun z : Square => (z.2 : ℝ) < 1) flipPair_meas.aemeasurable
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const)]
    exact A.safe.mono fun _ h => sub_lt_self _ h
  finite := by
    have hm : Measurable (fun z : Square => L z.2) := by unfold L; fun_prop
    rw [integrable_map_measure hm.aestronglyMeasurable flipPair_meas.aemeasurable]
    simpa only [Function.comp_def,L,flipPair,flipUnit,sub_sub_cancel] using! A.finite

def cost (z : Square) := -Real.log (Z (flipPair z))
@[fun_prop] theorem cost_m : Measurable cost := (Z_m.comp flipPair_meas).log.neg

theorem cost_int : Integrable cost (A.law : Measure Square) :=
  (integrable_map_measure Z_m.log.neg.aestronglyMeasurable
    flipPair_meas.aemeasurable).mp A.bg.site_integrable

theorem mean_eq : A.bg.mean = ∫ z, cost z ∂(A.law : Measure Square) :=
  integral_map flipPair_meas.aemeasurable Z_m.log.neg.aestronglyMeasurable

def start : Batch where
  law := ⟨Measure.dirac ((1,1) : Square),inferInstance⟩
  symm := Measure.map_dirac (f := Prod.swap) _
  safe := by simp
  finite := integrable_dirac (by simp)

theorem start_mean : start.bg.mean = 0 := by
  rw [mean_eq]
  simp [start,cost,Z,flipPair,flipUnit]

theorem symmetric_mul :
    (mulLaw A.law B.law : Measure Square).map Prod.swap = mulLaw A.law B.law := by
  rw [mulLaw_measure, Measure.map_map measurable_swap measurable_pairProduct]
  have e : Prod.swap ∘ pairProduct = pairProduct ∘ Prod.map Prod.swap Prod.swap := rfl
  rw [e, ← Measure.map_map measurable_pairProduct (measurable_swap.prodMap measurable_swap),
    ← Measure.map_prod_map _ _ measurable_swap measurable_swap, A.symm, B.symm]

theorem loss_add :
    (fun z => loss (pairProduct z)) =ᵐ[(A.law : Measure Square).prod (B.law : Measure Square)]
      fun z => loss z.1 + loss z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae A.safe,
    Measure.quasiMeasurePreserving_snd.ae B.safe] with z h k
  simp only [loss,pairProduct,Real.log_mul h.ne' k.ne',neg_add]

theorem int_fst :
    Integrable (fun z => loss z.1) ((A.law : Measure Square).prod (B.law : Measure Square)) := by
  simpa only [mul_one] using
    A.finite.mul_prod (integrable_const (μ := (B.law : Measure Square)) (1 : ℝ))

theorem int_snd :
    Integrable (fun z => loss z.2) ((A.law : Measure Square).prod (B.law : Measure Square)) := by
  simpa only [one_mul] using
    (integrable_const (μ := (A.law : Measure Square)) (1 : ℝ)).mul_prod B.finite

def append : Batch where
  law := mulLaw A.law B.law
  symm := A.symmetric_mul B
  safe := by
    rw [mulLaw_measure, ae_map_iff (p := fun z : Square => 0 < (z.2 : ℝ)) measurable_pairProduct.aemeasurable
      (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd))]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae A.safe,
      Measure.quasiMeasurePreserving_snd.ae B.safe] with z h k
    exact mul_pos h k
  finite := by
    rw [mulLaw_measure, integrable_map_measure loss_m.aestronglyMeasurable
      measurable_pairProduct.aemeasurable]
    exact ((A.int_fst B).add (A.int_snd B)).congr (A.loss_add B).symm

def logMean := ∫ z, loss z ∂(A.law : Measure Square)

theorem logMean_append : (A.append B).logMean = A.logMean + B.logMean := by
  unfold logMean append
  dsimp only
  rw [mulLaw_measure, integral_map measurable_pairProduct.aemeasurable
    loss_m.aestronglyMeasurable,integral_congr_ae (A.loss_add B),
    integral_add (A.int_fst B) (A.int_snd B), integral_fun_fst loss, integral_fun_snd loss]
  simp

def moment (n l : ℕ) := mixedMoment (A.law : Measure Square) n l

theorem ext_moment (h : ∀ n l, A.moment n l = B.moment n l) : A = B := by
  have e : A.law = B.law := ProbabilityMeasure.toMeasure_injective (eq_of_all_mixedMoment h)
  cases A
  cases B
  cases e
  rfl

theorem moment_append (n l : ℕ) :
    (A.append B).moment n l = A.moment n l * B.moment n l :=
  mulLaw_moment _ _ _ _

def copies : ℕ → Batch
  | 0 => start
  | n+1 => (copies n).append A

theorem copies_logMean (n : ℕ) : (A.copies n).logMean = n * A.logMean := by
  induction n with
  | zero => simp [copies,start,logMean,loss]
  | succ n ih => rw [copies,logMean_append,ih,Nat.cast_succ,add_mul,one_mul]

theorem copies_moment (i n l : ℕ) : (A.copies i).moment n l = A.moment n l ^ i := by
  induction i with
  | zero => simp [copies,start,moment,mixedMoment]
  | succ i ih => rw [copies,moment_append,ih,pow_succ]

def table (i j : ℕ) := (A.copies i).append (B.copies j)

theorem table_moment (i j n l : ℕ) :
    (A.table B i j).moment n l = A.moment n l ^ i * B.moment n l ^ j := by
  rw [table,moment_append,copies_moment,copies_moment]

theorem table_old (i j : ℕ) : A.table B (i+1) j = (A.table B i j).append A := by
  apply ext_moment
  intro n l
  rw [moment_append,table_moment,table_moment,pow_succ]
  ring

theorem table_fresh (i j : ℕ) : A.table B i (j+1) = (A.table B i j).append B := by
  apply ext_moment
  intro n l
  rw [moment_append,table_moment,table_moment,pow_succ,mul_assoc]

theorem table_left (i : ℕ) : A.table B i 0 = A.copies i := by
  apply ext_moment
  intro n l
  rw [table_moment,copies_moment,pow_zero,mul_one]

theorem table_right (j : ℕ) : A.table B 0 j = B.copies j := by
  apply ext_moment
  intro n l
  rw [table_moment,copies_moment,pow_zero,one_mul]

end Batch
end Unified.ConcreteSite
