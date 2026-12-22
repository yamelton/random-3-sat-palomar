module
public import Unified.QuotientMeasures
import all Unified.QuotientMeasures
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section


/-! The product-intensity construction on the actual space of admissible measures. -/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval

def Intensity := { μ : Measure I // IsFiniteMeasure μ ∧ (∀ᵐ x : I ∂μ, 0 < (x : ℝ)) ∧
  (∀ᵐ x : I ∂μ, (x : ℝ) < 1) ∧ Integrable L μ }
def Literal := { μ : Measure I // IsProbabilityMeasure μ ∧
  (∀ᵐ x : I ∂μ, (x : ℝ) < 1) ∧ Integrable L μ }

instance (μ : Intensity) : IsFiniteMeasure μ.val := μ.property.1
instance (μ : Literal) : IsProbabilityMeasure μ.val := μ.property.1

def product {d : ℕ} (x : Fin d → I) : I :=
  ⟨∏ i, (x i : ℝ), Finset.prod_nonneg (fun i _ => (x i).2.1),
    Finset.prod_le_one₀ (fun i _ => (x i).2.1) (fun i _ => (x i).2.2)⟩

variable {d : ℕ} {r : ℝ}

lemma product_cont (d : ℕ) : Continuous (product (d := d)) :=
  (continuous_finset_prod Finset.univ fun i _ =>
    continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

lemma product_le (x : Fin d → I) (i : Fin d) : (product x : ℝ) ≤ (x i : ℝ) := by
  change ∏ j, (x j : ℝ) ≤ (x i : ℝ)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (x i).2.1
    (Finset.prod_le_one₀ (fun j _ => (x j).2.1) (fun j _ => (x j).2.2))

def iid (d : ℕ) (μ : Literal) : Measure (Fin d → I) := Measure.pi (fun _ => μ.val)
def raw (d : ℕ) (μ : Literal) : Measure I := (iid d μ).map product

lemma coord (μ : Literal) (i : Fin d) :
    MeasurePreserving (Function.eval i) (iid d μ) μ.val := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs, iid, ← univ_pi_update_univ,
    Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

lemma raw_admissible (hd : 0 < d) (μ : Literal) :
    (∀ᵐ x : I ∂raw d μ, (x : ℝ) < 1) ∧ Integrable L (raw d μ) := by
  let i : Fin d := ⟨0, hd⟩
  have he : ∀ᵐ x : Fin d → I ∂iid d μ, (x i : ℝ) < 1 :=
    (coord μ i).quasiMeasurePreserving.ae μ.property.2.1
  have hL : Measurable L :=
    ((measurable_const.sub measurable_subtype_coe).log).neg
  have hm := (product_cont d).measurable
  constructor
  · rw [raw, ae_map_iff hm.aemeasurable (measurableSet_lt measurable_subtype_coe measurable_const)]
    exact he.mono fun x hx => lt_of_le_of_lt (product_le x i) hx
  · rw [raw, integrable_map_measure hL.aestronglyMeasurable hm.aemeasurable]
    apply ((coord μ i).integrable_comp μ.property.2.2.aestronglyMeasurable |>.mpr
      μ.property.2.2).mono' (hL.comp hm).aestronglyMeasurable
    refine he.mono fun x hx => ?_
    have hp := product_le x i
    have ha := sub_pos.mpr hx
    have hb := sub_le_sub_left hp 1
    change ‖-Real.log (1 - (product x : ℝ))‖ ≤ -Real.log (1 - (x i : ℝ))
    rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (ha.le.trans hb)
      (sub_le_self _ (product x).2.1)))]
    exact neg_le_neg (Real.log_le_log ha hb)

def omega (hd : 0 < d) (r : ℝ) (μ : Literal) : Intensity :=
  ⟨ENNReal.ofReal (((d : ℝ) + 1) * r / 2) •
    ((raw d μ).restrict {x : I | 0 < (x : ℝ)}), by
    have hi : IsFiniteMeasure (raw d μ) := by unfold raw iid; infer_instance
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨by rw [Measure.smul_apply, smul_eq_mul]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    · exact Measure.ae_smul_measure
        (ae_restrict_mem (measurableSet_lt measurable_const measurable_subtype_coe)) _
    · exact Measure.ae_smul_measure (ae_restrict_of_ae (raw_admissible hd μ).1) _
    · exact (raw_admissible hd μ).2.restrict.smul_measure ENNReal.ofReal_ne_top⟩

lemma product_moments (d : ℕ) (μ : Literal) (n : ℕ) :
    moments (raw d μ) n = (moments μ.val n)^d := by
  erw [moments, raw, integral_map (product_cont d).measurable.aemeasurable
    (continuous_subtype_val.pow (n+1)).aestronglyMeasurable]
  change (∫ x : Fin d → I, (∏ i, (x i : ℝ))^(n+1) ∂iid d μ) = _
  simp_rw [← Finset.prod_pow]
  have he := integral_fintype_prod_eq_pow (ι := Fin d) (μ := μ.val) (fun x : I => (x : ℝ)^(n+1))
  rw [Fintype.card_fin] at he
  exact he

theorem omega_moments (hd : 0 < d) (hr : 0 < r) (μ : Literal) :
    moments (omega hd r μ).val = mass d r ∘ moments μ.val := by
  funext n
  unfold moments omega
  dsimp only
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact congrArg (((d : ℝ) + 1) * r / 2 * ·) (product_moments d μ n)
  · intro x hx
    have e : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx) x.2.1
    rw [e, zero_pow (Nat.succ_ne_zero _)]

end Unified.Quotient
