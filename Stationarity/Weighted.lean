module
public import Stationarity.TwoSigns
import all Stationarity.TwoSigns
@[expose] public section


/-! The two rows record the chance of at least one request. The normalizer
is the chance of no conflict. Under tilting, the numerator for the first
forced state is the chance of a request on the second sign only. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Stationarity.Signs
variable {Q : Law}

def Z (p : Square) : ℝ := 1 - (p.1:ℝ) * p.2
def N (p : Square) : ℝ := (1-(p.1:ℝ)) * p.2

@[fun_prop] theorem Z_m : Measurable Z := by unfold Z; fun_prop
@[fun_prop] theorem N_m : Measurable N := by unfold N; fun_prop

theorem N_pos (p : Square) : 0 ≤ N p :=
  mul_nonneg (sub_nonneg.mpr p.1.property.2) p.2.property.1

theorem N_le (p : Square) : N p ≤ Z p := by
  unfold N Z
  linarith only [p.2.property.2]

theorem Z_pos (p : Square) : 0 ≤ Z p := (N_pos p).trans (N_le p)

def u (p : Square) : UnitI :=
  ⟨N p / Z p, div_nonneg (N_pos p) (Z_pos p), by
    rcases (Z_pos p).eq_or_lt with he|hl
    · simp [← he]
    exact (div_le_one hl).mpr (N_le p)⟩

@[fun_prop] theorem u_m : Measurable u := (N_m.div Z_m).subtype_mk

theorem Zu (p : Square) : Z p * (u p : ℝ) = N p := by
  rcases (Z_pos p).eq_or_lt with he|hl
  · rw [← he, zero_mul]
    exact (N_pos p).antisymm (he ▸ N_le p : N p ≤ 0)
  exact mul_div_cancel₀ _ hl.ne'

def priorSafe (Q : Law) := ∀ᵐ p ∂(Q : Measure Square), (p.1:ℝ) < 1

theorem denom (h : priorSafe Q) : ∀ᵐ z ∂both Q, 0 < Z (pri z) := by
  unfold both
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact sub_pos.mpr ((mul_le_of_le_one_right z.1.1.property.1 z.2.1.property.2).trans_lt hz)

def t (z : Pair) : ℝ≥0∞ := ENNReal.ofReal (Z (post z) / Z (pri z))
def out (z : Pair) : Square := (u (pri z),u (post z))
def physical (Q : Law) := ((both Q).withDensity t).map out
def structural (Q : Law) := (both Q).map (fun z => u (pri z))

@[fun_prop] theorem out_m : Measurable out := by unfold out; fun_prop
@[fun_prop] theorem t_m : Measurable t := by unfold t; fun_prop

theorem agree_N (hc : Calibrated (Q : Measure Square)) {g : Square → ℝ≥0∞}
    (mg : Measurable g) :
    (∫⁻ z, ENNReal.ofReal (N (post z)) * g (pri z) ∂both Q) =
      ∫⁻ z, ENNReal.ofReal (N (pri z)) * g (pri z) ∂both Q := by
  have he (p : Square) : ENNReal.ofReal (N p) = miss p.1 * hit p.2 :=
    ENNReal.ofReal_mul (sub_nonneg.mpr p.1.property.2)
  simp_rw [he]
  exact agree_pair miss_m hit_m (agree_miss hc) (agree_hit hc) mg

theorem agree_Z (hc : Calibrated (Q : Measure Square)) {g : Square → ℝ≥0∞}
    (mg : Measurable g) :
    (∫⁻ z, ENNReal.ofReal (Z (post z)) * g (pri z) ∂both Q) =
      ∫⁻ z, ENNReal.ofReal (Z (pri z)) * g (pri z) ∂both Q := by
  have he (p : Square) : ENNReal.ofReal (Z p) =
      1 * miss p.2 + ENNReal.ofReal (N p) := by
    rw [one_mul,miss,← ENNReal.ofReal_add (sub_nonneg.mpr p.2.property.2) (N_pos p)]
    unfold Z N
    congr 1
    ring
  have hc1 : agrees Q (fun _ => 1) := fun _ _ => rfl
  simp_rw [he,add_mul]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    agree_pair measurable_const miss_m hc1 (agree_miss hc) mg, agree_N hc mg]

theorem tilted (hc : Calibrated (Q : Measure Square)) (hs : priorSafe Q)
    {g : Square → ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ z, t z * g (pri z) ∂both Q) = ∫⁻ z, g (pri z) ∂both Q := by
  let k := fun p => ENNReal.ofReal ((Z p)⁻¹) * g p
  have mk : Measurable k := by unfold k; fun_prop
  have ht (z : Pair) : t z * g (pri z) = ENNReal.ofReal (Z (post z)) * k (pri z) := by
    unfold t k
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Z_pos _), mul_assoc]
  simp_rw [ht]
  rw [agree_Z hc mk]
  apply lintegral_congr_ae
  filter_upwards [denom hs] with z hz
  unfold k
  rw [← mul_assoc, ← ENNReal.ofReal_mul hz.le, mul_inv_cancel₀ hz.ne', ENNReal.ofReal_one, one_mul]

theorem tilted_u (hc : Calibrated (Q : Measure Square))
    {g : Square → ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ z, t z * (hit (u (post z)) * g (pri z)) ∂both Q) =
      ∫⁻ z, hit (u (pri z)) * g (pri z) ∂both Q := by
  let k := fun p => ENNReal.ofReal ((Z p)⁻¹) * g p
  have mk : Measurable k := by unfold k; fun_prop
  have ht (z : Pair) : t z * (hit (u (post z)) * g (pri z)) =
      ENNReal.ofReal (N (post z)) * k (pri z) := by
    unfold t k hit
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Z_pos _), mul_assoc, mul_left_comm
      (ENNReal.ofReal (Z (pri z))⁻¹), ← mul_assoc, ← ENNReal.ofReal_mul (Z_pos _), Zu]
  simp_rw [ht]
  rw [agree_N hc mk]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only [k, hit]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (N_pos _), ← div_eq_mul_inv]
  rfl

end Stationarity.Signs
