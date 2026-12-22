module
public import ThreeSat.Stability.Flexible
import all ThreeSat.Stability.Flexible
@[expose] public section


/-! Scale a freely chosen weight by the reciprocal of its lower comparison
constant. Increasing the common contraction constant to at least 0.99
also covers the radial estimate used in the path argument. -/
open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

theorem scale_test (f : ℝ → ℝ) (d t : ℝ) :
    test (fun y => d * f y) t = fun z => d * test f t z := by
  funext z
  unfold test
  ring

theorem normalize {P : Data} {rate : ℝ} {f : ℝ → ℝ} {l u b : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hb : b < 1)
    (bounds : ∀ t ∈ Ico (0:ℝ) 1, l*(1-t)⁻¹ ≤ f t ∧ f t ≤ u*(1-t)⁻¹)
    (hI : ∀ t ∈ Ico (0:ℝ) 1, Integrable (test f t) P.joint ∧
       2*rate * (∫ z, test f t z ∂P.joint) ≤ b * f t)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, Integrable (Data.pointJ t) P.joint ∧
       2*rate * (∫ z, Data.pointJ t z ∂P.joint) ≤ b * g t) :
    Nonempty (Witness P rate) := by
  have he (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : (1-t)⁻¹ ≤ l⁻¹ * f t := by
    exact (le_inv_mul_iff₀ hl).mpr (bounds t ht).1
  refine ⟨⟨fun t => l⁻¹*f t,l⁻¹*u/2,by positivity,?_,max q b,le_max_left _ _,
    max_lt q_lt_one hb,?_,?_⟩⟩
  · intro t ht
    refine ⟨he t ht,(mul_le_mul_of_nonneg_left (bounds t ht).2 (inv_pos.mpr hl).le).trans_eq ?_⟩
    ring
  · intro t ht
    rw [scale_test]
    refine ⟨(hI t ht).1.const_mul _,?_⟩
    rw [integral_const_mul, mul_left_comm]
    have hn := (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le)).trans (he t ht)
    refine (mul_le_mul_of_nonneg_left (hI t ht).2 (inv_pos.mpr hl).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  · intro t ht
    exact ⟨(hJ t ht).1, (hJ t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (g_pos (Ico_subset_Icc_self ht)).le)⟩

end ThreeSat.Stability
