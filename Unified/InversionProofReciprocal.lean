module
public import Unified.InversionProofAtoms
import all Unified.InversionProofAtoms
@[expose] public section


/-! The denominator, equation (36), obtained from the independently
constructed Fourier law. All modes are summed and all integrals are absolute. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Set Filter Signs AddClause
open scoped ComplexConjugate Topology


def tag (k : ℕ) (μ : Measure ℝ) : Measure Point := μ.map (Prod.mk k)

instance (k : ℕ) (μ : Measure ℝ) [SFinite μ] : SFinite (tag k μ) := by
  unfold tag; infer_instance

instance (k : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (tag k μ) := by
  unfold tag; infer_instance

theorem tag_int (k : ℕ) (μ : Measure ℝ) {f : Point → ℂ} (h : Measurable f) :
    (∫ i, f i ∂tag k μ) = ∫ s, f (k,s) ∂μ :=
  integral_map (by fun_prop) h.aestronglyMeasurable

theorem tag_integrable (k : ℕ) (μ : Measure ℝ) {f : Point → ℂ} (h : Measurable f) :
    Integrable f (tag k μ) ↔ Integrable (fun s => f (k,s)) μ :=
  integrable_map_measure h.aestronglyMeasurable (by fun_prop)

def den : Measure Point := Measure.sum fun k => tag k (freq k)

theorem freq_total : ∑' k, freq k univ ≤ 1 := by
  have hs : HasSum (fun k : ℕ => (1/2:ℝ)^(k+1)) 1 := by
    have H := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
    norm_num at H
    simpa [pow_succ] using H
  have h (k : ℕ) : freq k univ = ENNReal.ofReal ((1/2:ℝ)^(k+1)) := by
    rw [← freq_mass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,hs.tsum_eq]
  simp

instance den_finite : IsFiniteMeasure den := by
  constructor
  rw [den,Measure.sum_apply _ MeasurableSet.univ]
  have e (k : ℕ) : tag k (freq k) univ = freq k univ := by
    rw [tag,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  simp_rw [e]
  exact freq_total.trans_lt ENNReal.one_lt_top

@[fun_prop] theorem atom_m (a b : ℝ) : Measurable (fun s => atom s a b) := by
  apply Measurable.mul
  · fun_prop
  · exact Complex.continuous_conj.measurable.comp (by fun_prop)

@[fun_prop] theorem base_m (a b : ℝ) : Measurable (base a b) :=
  (atom_m a b).comp (show Measurable (fun i : Point => exponentB i.1 i.2) by
    unfold exponentB; fun_prop)

variable {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
include ha hb

theorem ratio_lt : a*b/(a+b) < 1 := by
  have h := mul_le_of_le_one_right ha.1.le hb.2
  exact (div_lt_one (add_pos ha.1 hb.1)).mpr (h.trans_lt (lt_add_of_pos_right _ hb.1))

theorem base_int : Integrable (base a b) den := by
  apply (integrable_const (a^(-(1/2):ℝ)*b^(-(1/2):ℝ))).mono' (base_m a b).aestronglyMeasurable
  refine Eventually.of_forall fun i => ?_
  rw [base,atom,norm_mul,RCLike.norm_conj,
    Complex.norm_cpow_eq_rpow_re_of_pos ha.1,Complex.norm_cpow_eq_rpow_re_of_pos hb.1]
  have h := (band_all 0 i.1 0 i.2).prior
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 h)
    (Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2 h)
    (Real.rpow_nonneg hb.1.le _) (Real.rpow_nonneg ha.1.le _)

omit ha hb in
theorem denominator : Reciprocal den := by
  intro a b ha hb
  have H := base_int ha hb
  refine ⟨H,?_⟩
  unfold den at *
  rw [integral_sum_measure H]
  simp_rw [fun k => tag_int k (freq k) (base_m a b),base_piece ha.1 hb.1]
  have h := (hasSum_geometric_of_lt_one (div_nonneg (mul_nonneg ha.1.le hb.1.le)
    (add_nonneg ha.1.le hb.1.le)) (ratio_lt ha hb)).div_const (a+b)
  rw [← Complex.ofReal_tsum,h.tsum_eq]
  have s := add_pos ha.1 hb.1
  have t := sub_pos.mpr (ratio_lt ha hb)
  have m : 0 < mix a b := by
    exact sub_pos.mpr ((div_lt_one s).mp (ratio_lt ha hb))
  congr 1
  unfold mix at *
  field_simp

end Stationarity.PoissonMix.Inversion
