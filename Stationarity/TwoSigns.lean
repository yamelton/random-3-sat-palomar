module
public import Stationarity.RowCalibration
import all Stationarity.RowCalibration
@[expose] public section


/-! Calibration survives the signed variable. Work with nonnegative tests
so that a small prior denominator never requires a uniform cutoff. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Stationarity.Signs
variable {Q : Law}

def hit (x : UnitI) := ENNReal.ofReal (x : ℝ)
def miss (x : UnitI) := ENNReal.ofReal (1-(x:ℝ))
@[fun_prop] theorem hit_m : Measurable hit := by unfold hit; fun_prop
@[fun_prop] theorem miss_m : Measurable miss := by unfold miss; fun_prop

theorem bit_test (Q : Law) (s : C(Square, UnitI)) (g : Square → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ p, g p ∂bitReport Q s) =
      (∫⁻ p, hit (s p) * g (p.1,1) ∂(Q : Measure Square)) +
      (∫⁻ p, miss (s p) * g (p.1,0) ∂(Q : Measure Square)) := by
  let k (b : UnitI) := fun p : Square => (p.1,b)
  have hk (b : UnitI) : Measurable (k b) := measurable_fst.prodMk measurable_const
  change (∫⁻ p, g p ∂(((Q : Measure Square).withDensity (hit ∘ s)).map (k 1) +
      ((Q : Measure Square).withDensity (miss ∘ s)).map (k 0))) = _
  rw [lintegral_add_measure, lintegral_map hg (hk 1), lintegral_map hg (hk 0),
    lintegral_withDensity_eq_lintegral_mul _ (hit_m.comp s.continuous.measurable) (g := fun a => g (k 1 a)) (hg.comp (hk 1)),
    lintegral_withDensity_eq_lintegral_mul _ (miss_m.comp s.continuous.measurable) (g := fun a => g (k 0 a)) (hg.comp (hk 0))]
  rfl

def agrees (Q : Law) (f : UnitI → ℝ≥0∞) := ∀ g : UnitI → ℝ≥0∞, Measurable g →
  (∫⁻ p, f p.2 * g p.1 ∂(Q : Measure Square)) =
    ∫⁻ p, f p.1 * g p.1 ∂(Q : Measure Square)

theorem agree_hit (hc : Calibrated (Q : Measure Square)) : agrees Q hit := by
  intro g hg
  let h (p : Square) := hit p.2 * g p.1
  have hm : Measurable h := (hit_m.comp measurable_snd).mul (hg.comp measurable_fst)
  have e := bit_test Q reportCoord h hm
  rw [← bitReport_prior_eq_report hc, bit_test Q priorCoord h hm] at e
  simpa [h,hit,priorCoord,reportCoord] using e.symm

theorem agree_miss (hc : Calibrated (Q : Measure Square)) : agrees Q miss := by
  intro g hg
  let h (p : Square) := miss p.2 * g p.1
  have hm : Measurable h := (miss_m.comp measurable_snd).mul (hg.comp measurable_fst)
  have e := bit_test Q reportCoord h hm
  rw [← bitReport_prior_eq_report hc, bit_test Q priorCoord h hm] at e
  simpa [h,miss,priorCoord,reportCoord] using e.symm

def both (Q : Law) := (Q : Measure Square).prod (Q : Measure Square)
instance both_prob (Q : Law) : IsProbabilityMeasure (both Q) := by unfold both; infer_instance

abbrev Pair := Square × Square
def pri (z : Pair) : Square := (z.1.1,z.2.1)
def post (z : Pair) : Square := (z.1.2,z.2.2)
@[fun_prop] theorem pri_m : Measurable pri := by unfold pri; fun_prop
@[fun_prop] theorem post_m : Measurable post := by unfold post; fun_prop

theorem agree_pair {a b : UnitI → ℝ≥0∞} (ma : Measurable a) (mb : Measurable b)
    (ha : agrees Q a) (hb : agrees Q b) {g : Square → ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ z, a (post z).1 * b (post z).2 * g (pri z) ∂both Q) =
      ∫⁻ z, a (pri z).1 * b (pri z).2 * g (pri z) ∂both Q := by
  let L (z : Pair) := a (post z).1 * b (post z).2 * g (pri z)
  let M (z : Pair) := a (post z).1 * b (pri z).2 * g (pri z)
  let R (z : Pair) := a (pri z).1 * b (pri z).2 * g (pri z)
  have hL : Measurable L := by unfold L; fun_prop
  have hM : Measurable M := by unfold M; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  change (∫⁻ z, L z ∂both Q) = ∫⁻ z, R z ∂both Q
  trans ∫⁻ z, M z ∂both Q
  · unfold both
    rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hM.aemeasurable]
    apply lintegral_congr
    intro x
    have e := hb (fun t => a x.2 * g (x.1,t)) (by fun_prop)
    simpa only [L,M,post,pri,mul_left_comm,mul_comm,mul_assoc] using e
  · unfold both
    rw [lintegral_prod_symm _ hM.aemeasurable, lintegral_prod_symm _ hR.aemeasurable]
    apply lintegral_congr
    intro x
    have e := ha (fun t => b x.1 * g (t,x.1)) (by fun_prop)
    simpa only [M,R,post,pri,mul_assoc] using e

end Stationarity.Signs
