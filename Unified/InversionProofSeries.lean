module
public import Unified.InversionProofReciprocal
import all Unified.InversionProofReciprocal
@[expose] public section


/-! All posterior modes from order two onwards. The old entropyTail
expansion has exactly the coefficients needed by the Fourier kernel. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Set Filter Signs AddClause
open scoped ComplexConjugate Topology


def raw (a b : ℝ) (i : Point) := atom (exponentA i.1 i.2) a b

def high : Measure Point := Measure.sum fun k =>
  ENNReal.ofReal (momentWeight (k,0)) • tag (k+2) (freq k)

instance high_finite : IsFiniteMeasure high := by
  constructor
  rw [high,Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g:=fun k => freq k univ) ?_)
    (freq_total.trans_lt ENNReal.one_lt_top)
  intro k
  rw [Measure.smul_apply,tag,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    smul_eq_mul]
  have hw := momentWeight_sum.summable.le_tsum k (fun n _ => (momentWeight_pos (n,0)).le)
  rw [momentWeight_sum.tsum_eq] at hw
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hw)

@[fun_prop] theorem raw_m (a b : ℝ) : Measurable (raw a b) :=
  (atom_m a b).comp (show Measurable (fun i : Point => exponentA i.1 i.2) by
    unfold exponentA; fun_prop)

@[fun_prop] theorem upper_m (a b : ℝ) : Measurable (upper a b) := by
  apply (raw_m _ _).sub
  unfold cancel residue
  exact Measurable.ite (measurable_fst (measurableSet_singleton (1:ℕ))) (by fun_prop)
    measurable_const

theorem raw_bound {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (i : Point) : ‖raw a b i‖ ≤ 1 := by
  have hp := (band_all i.1 0 i.2 0).pos
  rw [raw,atom,norm_mul,RCLike.norm_conj,
    Complex.norm_cpow_eq_rpow_re_of_nonneg ha.1 hp.ne',
    Complex.norm_cpow_eq_rpow_re_of_nonneg hb.1 hp.ne']
  exact mul_le_one₀ (Real.rpow_le_one ha.1 ha.2 hp.le)
    (Real.rpow_nonneg hb.1 _) (Real.rpow_le_one hb.1 hb.2 hp.le)

theorem upper_zero_left (b : ℝ) : upper 0 b = fun _ => 0 := by
  funext i
  have he : exponentA i.1 i.2 ≠ 0 := fun h =>
    (band_all i.1 0 i.2 0).pos.ne' (by rw [h]; rfl)
  simp [upper,atom,cancel,residue,E,Complex.zero_cpow he]

theorem upper_zero_right (a : ℝ) : upper a 0 = fun _ => 0 := by
  funext i
  have he : exponentA i.1 i.2 ≠ 0 := fun h =>
    (band_all i.1 0 i.2 0).pos.ne' (by rw [h]; rfl)
  simp [upper,atom,cancel,residue,E,Complex.zero_cpow he]

theorem high_clear : ∀ᵐ i ∂high, i.1 ≠ 1 := by
  rw [high,Measure.ae_sum_iff]
  intro k
  apply Measure.ae_smul_measure
  rw [tag]
  apply (ae_map_iff (by fun_prop) (measurable_fst (measurableSet_singleton (1:ℕ))).compl).mpr
  exact Eventually.of_forall fun s => by simp

theorem high_sum {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Integrable (upper a b) high ∧
    (∫ i, upper a b i ∂high) = ↑((a+b)*entropyTail (a*b/(a+b))) := by
  have he : upper a b =ᵐ[high] raw a b := by
    filter_upwards [high_clear] with i hi
    simp [upper,raw,cancel,hi]
  have hi : Integrable (raw a b) high :=
    (integrable_const 1).mono' (raw_m a b).aestronglyMeasurable
      (Eventually.of_forall (raw_bound ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩))
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  unfold high at *
  rw [integral_sum_measure hi]
  have h := (entropyTail_series (x:=a*b/(a+b)) ⟨div_nonneg (mul_nonneg ha.1.le hb.1.le)
    (add_nonneg ha.1.le hb.1.le),(ratio_lt ha hb).le⟩).mul_left (a+b)
  rw [← h.tsum_eq,Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (momentWeight_pos _).le,
    tag_int _ _ (raw_m a b),Complex.real_smul]
  change _ * (∫ s, atom (exponentA (k+2) s) a b ∂freq k) = _
  rw [post_piece ha.1 hb.1,← Complex.ofReal_mul]
  congr 1
  ring

end Stationarity.PoissonMix.Inversion
