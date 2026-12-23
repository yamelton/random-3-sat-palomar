module
public import Unified.ConcreteSitePoisson
import all Unified.ConcreteSitePoisson
@[expose] public section


/-! A single padded arrival. The two signs each have intensity w.
Unused mass is placed at the identity survival pair. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal

structure Fits (w : Intensity) (q : ℝ) : Prop where
  pos : 0 < q
  bound : 2 * w.val.real univ ≤ q

def common (w v : Intensity) := 1 + 2 * w.val.real univ + 2 * v.val.real univ

theorem common_fits (w v : Intensity) : Fits w (common w v) ∧ Fits v (common w v) := by
  have hw : 0 ≤ w.val.real univ := measureReal_nonneg
  have hv : 0 ≤ v.val.real univ := measureReal_nonneg
  unfold common
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩

def minus (p : I) : Square := (1,flipUnit p)
def plus (p : I) : Square := (flipUnit p,1)
@[fun_prop] theorem minus_m : Measurable minus := measurable_const.prodMk flipUnit_meas
@[fun_prop] theorem plus_m : Measurable plus := flipUnit_meas.prodMk measurable_const

variable {w : Intensity} {q : ℝ} (h : Fits w q)

def slack (w : Intensity) (q : ℝ) := 1 - 2/q * w.val.real univ

include h in
theorem slack_nn : 0 ≤ slack w q := by
  rw [slack, sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ h.pos,one_mul]
  exact h.bound

def single (w : Intensity) (q : ℝ) : Measure Square :=
  ENNReal.ofReal (slack w q) • Measure.dirac (1 : Square) +
  ENNReal.ofReal (1/q) • (w.val.map plus + w.val.map minus)

include h in
theorem single_prob : IsProbabilityMeasure (single w q) := by
  have hq := h.pos
  have hw : 0 ≤ w.val.real univ := measureReal_nonneg
  constructor
  rw [single,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.add_apply,Measure.map_apply plus_m MeasurableSet.univ,
    Measure.map_apply minus_m MeasurableSet.univ,preimage_univ,preimage_univ,
    measure_univ,smul_eq_mul,smul_eq_mul,mul_one]
  have e : ENNReal.ofReal (w.val.real univ) = w.val univ :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← e,← ENNReal.ofReal_add hw hw,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (slack_nn h) (by positivity)]
  rw [slack,show 1 - 2/q * w.val.real univ + 1/q * (w.val.real univ + w.val.real univ)
      = 1 by ring,ENNReal.ofReal_one]

def mark : Batch where
  law := ⟨single w q,single_prob h⟩
  symm := by
    change (single w q).map Prod.swap = single w q
    rw [single, Measure.map_add _ _ measurable_swap,Measure.map_smul _ measurable_swap.aemeasurable,Measure.map_smul _ measurable_swap.aemeasurable,
      Measure.map_dirac, Measure.map_add _ _ measurable_swap,
      Measure.map_map measurable_swap plus_m, Measure.map_map measurable_swap minus_m,
      add_comm (w.val.map (Prod.swap ∘ plus))]
    rfl
  safe := by
    have hm : MeasurableSet {z : Square | 0 < (z.2:ℝ)} :=
      measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd)
    apply ae_add_measure_iff.mpr
    refine ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨?_,?_⟩) _⟩
    · exact (ae_map_iff plus_m.aemeasurable hm).mpr
        (Eventually.of_forall fun _ => zero_lt_one)
    · exact (ae_map_iff minus_m.aemeasurable hm).mpr
        (w.property.2.2.1.mono fun _ hx => sub_pos.mpr hx)
  finite := by
    apply Integrable.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply Integrable.add_measure
    · rw [integrable_map_measure loss_m.aestronglyMeasurable plus_m.aemeasurable]
      simpa only [Function.comp_def,loss,plus] using!
        (integrable_const (μ := w.val) (-Real.log (1:ℝ)))
    · rw [integrable_map_measure loss_m.aestronglyMeasurable minus_m.aemeasurable]
      exact w.property.2.2.2

theorem mark_integral {f : Square → ℝ} (hm : Measurable f)
    (hi : Integrable f ((mark h).law : Measure Square)) :
    (∫ z, f z ∂((mark h).law : Measure Square)) =
      slack w q * f 1 + 1/q * ((∫ p, f (plus p) ∂w.val) + ∫ p, f (minus p) ∂w.val) := by
  have hq := h.pos
  change Integrable f (single w q) at hi
  change (∫ z, f z ∂single w q) = _
  rw [single,integrable_add_measure] at hi
  have hj := (integrable_smul_measure (ENNReal.ofReal_pos.mpr
    (one_div_pos.mpr hq)).ne' ENNReal.ofReal_ne_top).mp hi.2
  rw [integrable_add_measure] at hj
  rw [single,integral_add_measure hi.1 hi.2, integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (slack_nn h),ENNReal.toReal_ofReal (one_div_pos.mpr hq).le,
    smul_eq_mul,smul_eq_mul,integral_dirac,integral_add_measure hj.1 hj.2,
    integral_map plus_m.aemeasurable hm.aestronglyMeasurable,
    integral_map minus_m.aemeasurable hm.aestronglyMeasurable]

theorem mark_log : (mark h).logMean = 1/q * ∫ p, L p ∂w.val := by
  rw [Batch.logMean,mark_integral h loss_m (mark h).finite]
  simp [loss,minus,plus,flipUnit,L]

/-- The nonpositive exponent of the nth survival moment per sign. -/
def exponent (w : Intensity) (n : ℕ) := ∫ p, ((1 - (p:ℝ))^n - 1) ∂w.val

theorem exponent_eq (w : Intensity) (n : ℕ) :
    exponent w n = (∫ p, (1 - (p:ℝ))^n ∂w.val) - w.val.real univ := by
  have hc : Continuous (fun p : I => (1 - (p:ℝ))^n) := by fun_prop
  rw [exponent, integral_sub (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _),integral_const,smul_eq_mul,mul_one]

@[simp] theorem exponent_zero (w : Intensity) : exponent w 0 = 0 := by simp [exponent]

theorem exponent_one (w : Intensity) : exponent w 1 = -moments w.val 0 := by
  simp [exponent,moments,sub_eq_add_neg,add_assoc,add_comm,integral_neg]

theorem mark_moment (n l : ℕ) :
    q * ((mark h).moment n l - 1) = exponent w n + exponent w l := by
  have hc : Continuous (fun z : Square => (z.2:ℝ)^n * (z.1:ℝ)^l) := by fun_prop
  have hq := h.pos
  rw [Batch.moment,mixedMoment,mark_integral h hc.measurable
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    exponent_eq, exponent_eq]
  simp only [plus,minus,flipUnit,Prod.fst_one,Prod.snd_one,show ((1 : I):ℝ) = 1 from rfl,one_pow,
    one_mul,mul_one,slack]
  field_simp
  ring

end Unified.ConcreteSite
