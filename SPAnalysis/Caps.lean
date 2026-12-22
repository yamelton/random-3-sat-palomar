module
public import SPAnalysis.Continuity
import all SPAnalysis.Continuity
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SurveyPropagation

/-- Including finiteness in the inverse cap prevents the Bochner integral
convention for nonintegrable functions from changing the class. -/
theorem inverse_cap_iff_heads (x : Law) (M : ℝ) :
    finiteInverse x ∧ inverseMoment x ≤ M ↔
      ∀ n, ∑ h ∈ Finset.range n, moment x h ≤ M := by
  constructor
  · rintro ⟨hi,hM⟩ n
    exact (moment_head_le_inverse x hi n).trans hM
  · intro hM
    have pos (h : ℕ) : 0 ≤ moment x h := integral_nonneg fun r => pow_nonneg r.2.1 _
    have hs := summable_of_sum_range_le pos hM
    have point (r : Message) : ENNReal.ofReal ((1-(r:ℝ))⁻¹) = ∑' h : ℕ, ENNReal.ofReal ((r:ℝ)^h) := by
      rw [← (hasSum_geometric_of_lt_one r.2.1 r.2.2).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun h => pow_nonneg r.2.1 h) (hasSum_geometric_of_lt_one r.2.1 r.2.2).summable]
    have integralPow (h : ℕ) : ∫⁻ r, ENNReal.ofReal ((r:ℝ)^h) ∂(x : Measure Message) = ENNReal.ofReal (moment x h) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_monomial x h) (ae_of_all _ (fun r => pow_nonneg r.2.1 h))).symm
    have ll : ∫⁻ r : Message, ENNReal.ofReal ((1-(r:ℝ))⁻¹) ∂(x : Measure Message) =
        ENNReal.ofReal (∑' h, moment x h) := by
      simp_rw [point]
      rw [lintegral_tsum (fun n => (by fun_prop : Measurable (fun r : Message => ENNReal.ofReal ((r:ℝ)^n))).aemeasurable)]
      simp only [integralPow,ENNReal.ofReal_tsum_of_nonneg pos hs]
    have hm : Measurable (fun r : Message => (1-(r:ℝ))⁻¹) := by fun_prop
    have hi : finiteInverse x := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun r : Message => inv_nonneg.mpr (sub_pos.mpr r.2.2).le)).mpr (ll ▸ ENNReal.ofReal_lt_top)⟩
    refine ⟨hi,?_⟩
    rw [← (hasSum_moments x hi).tsum_eq]
    exact hs.tsum_le_of_sum_range_le hM

theorem inverse_cap_closed (M : ℝ) : IsClosed {x : Law | finiteInverse x ∧ inverseMoment x ≤ M} := by
  have heq : {x : Law | finiteInverse x ∧ inverseMoment x ≤ M} =
      ⋂ n : ℕ, {x : Law | ∑ h ∈ Finset.range n, moment x h ≤ M} := by ext; simp [inverse_cap_iff_heads]
  rw [heq]
  exact isClosed_iInter (fun n => isClosed_le (continuous_finset_sum _ (fun h _ => moment_continuous h)) continuous_const)

/-- Probability of the high-message tail in the original half-open space.
It is uniform over all laws with the same inverse cap. -/
theorem inverse_tail_probability (x : Law) (hi : finiteInverse x) (M : ℝ) (hM : inverseMoment x ≤ M)
    {a : ℝ} (ha : 0 < a) : (x : Measure Message).real {r | (1-a) ≤ (r:ℝ)} ≤ a*M := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := (x : Measure Message))
    (ae_of_all _ fun r : Message => inv_nonneg.mpr (sub_pos.mpr r.2.2).le) hi (a⁻¹)
  have eqset : {r : Message | a⁻¹ ≤ (1-(r:ℝ))⁻¹}={r : Message | 1-a ≤ (r:ℝ)} := by
    ext r
    simp only [mem_setOf_eq]
    rw [inv_le_inv₀ ha (sub_pos.mpr r.2.2)]
    constructor <;> intro h' <;> linarith
  rw [eqset] at h
  change a⁻¹*_ ≤ inverseMoment x at h
  have z := mul_le_mul_of_nonneg_left (h.trans hM) ha.le
  simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using z

end SurveyPropagation
