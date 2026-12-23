module
public import Unified.ConcreteSiteMark
import all Unified.ConcreteSiteMark
@[expose] public section


/-! The two possible insertions have equal cost in a symmetric background.
The integral is absolutely convergent at every finite count. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal

namespace Batch
variable (A : Batch) {w : Intensity} {q : ℝ} (h : Fits w q)

def after (y : Square) := ∫ z, cost (pairProduct (z,y)) ∂(A.law : Measure Square)

theorem after_m : Measurable A.after :=
  (cost_m.comp measurable_pairProduct).stronglyMeasurable.integral_prod_left'.measurable

theorem after_one : A.after 1 = A.bg.mean := by
  rw [after,mean_eq]
  simp [cost,Z,pairProduct,flipPair,flipUnit]

theorem after_swap (p : I) : A.after (minus p) = A.after (plus p) := by
  have hm : Measurable (fun z : Square => cost (pairProduct (z,minus p))) :=
    cost_m.comp (measurable_pairProduct.comp (measurable_id.prodMk measurable_const))
  rw [after,← A.symm,integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable,after]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp [cost,Z,pairProduct,flipPair,flipUnit,plus,minus,mul_comm]

theorem append_int (B : Batch) :
    Integrable (fun p => cost (pairProduct p))
      ((A.law : Measure Square).prod (B.law : Measure Square)) := by
  have h := (A.append B).cost_int
  change Integrable cost (mulLaw A.law B.law : Measure Square) at h
  rw [mulLaw_measure,integrable_map_measure cost_m.aestronglyMeasurable
    measurable_pairProduct.aemeasurable] at h
  exact h

theorem mean_append (B : Batch) :
    (A.append B).bg.mean = ∫ y, A.after y ∂(B.law : Measure Square) := by
  rw [mean_eq]
  change (∫ z, cost z ∂(mulLaw A.law B.law : Measure Square)) = _
  rw [mulLaw_measure,integral_map measurable_pairProduct.aemeasurable
    cost_m.aestronglyMeasurable,integral_prod_symm _ (A.append_int B)]
  rfl

theorem newZ_eq (z : Square) (p : I) :
    Background.newZ (flipPair z) p = Z (flipPair (pairProduct (z,plus p))) := by
  simp [Background.newZ,Z,flipPair,flipUnit,pairProduct,plus]
  ring

theorem partial_int (w : Intensity) :
    Integrable (fun t => cost (pairProduct (t.1,plus t.2)))
      ((A.law : Measure Square).prod w.val) := by
  have hi : Integrable (fun t => loss t.1) ((A.law : Measure Square).prod w.val) := by
    simpa only [mul_one] using A.finite.mul_prod (integrable_const (μ := w.val) (1:ℝ))
  apply hi.mono' (cost_m.comp (measurable_pairProduct.comp
    (measurable_fst.prodMk (plus_m.comp measurable_snd)))).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae A.safe] with t ht
  let z := flipPair (pairProduct (t.1,plus t.2))
  have hs : (z.2:ℝ) = 1 - (t.1.2:ℝ) := by simp [z,flipPair,flipUnit,pairProduct,plus]
  have hz : (z.2:ℝ) < 1 := hs.trans_lt (sub_lt_self _ ht)
  obtain ⟨hp,he,_⟩ := Background.limits z hz
  change ‖-Real.log (Z z)‖ ≤ -Real.log (t.1.2:ℝ)
  rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le he))]
  apply neg_le_neg
  refine Real.log_le_log ht ?_
  have hh := sub_le_sub_left (mul_le_of_le_one_left z.2.2.1 z.1.2.2) (1:ℝ)
  nth_rw 1 [hs] at hh
  rw [sub_sub_cancel] at hh
  exact hh

theorem after_plus (w : Intensity) :
    (∫ p, A.after (plus p) ∂w.val) =
      ∫ zp, -Real.log (Background.newZ zp.1 zp.2) ∂A.bg.μ.prod w.val := by
  have e : A.bg.μ.prod w.val =
      ((A.law : Measure Square).prod w.val).map (Prod.map flipPair id) := by
    simpa only [Measure.map_id] using! Measure.map_prod_map (A.law : Measure Square)
      w.val flipPair_meas (measurable_id (α := I))
  have hm : Measurable (fun zp : Square × I => -Real.log (Background.newZ zp.1 zp.2)) := by
    unfold Background.newZ
    fun_prop
  unfold after
  rw [e,integral_map (flipPair_meas.prodMap measurable_id).aemeasurable hm.aestronglyMeasurable,
    ← integral_prod_symm _ (A.partial_int w)]
  simp only [Prod.map_fst,Prod.map_snd,id_eq,newZ_eq,cost]

theorem padded :
    (A.append (mark h)).bg.mean = A.bg.padded q w := by
  rw [mean_append,mark_integral h A.after_m (A.append_int (mark h)).integral_prod_right,
    after_one,Background.padded]
  simp_rw [A.after_swap, A.after_plus]
  unfold slack
  ring

end Batch
end Unified.ConcreteSite
