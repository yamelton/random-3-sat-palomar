module
public import ThreeSat.Stability.First
import all ThreeSat.Stability.First
@[expose] public section


/-! The two stability inequalities with a common constant. -/

open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

theorem h_compare {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (1-t)⁻¹ ≤ h t ∧ h t ≤ (1/(1-γ)) * (1-t)⁻¹ := by
  have ha := sub_pos.mpr (mul_mem ⟨γ_pos.le,γ_lt_one⟩ (Ico_subset_Icc_self ht)).2
  have hu := sub_pos.mpr ht.2
  have hg := sub_pos.mpr γ_lt_one
  rw [h, ← one_div, mul_comm (1/(1-γ)) (1/(1-t)), div_mul_div_comm,one_mul]
  constructor
  · exact one_div_le_one_div_of_le (mul_pos hu ha)
      (mul_le_of_le_one_right hu.le (sub_le_self _ (mul_nonneg γ_pos.le ht.1)))
  · exact one_div_le_one_div_of_le (mul_pos hu hg) (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_of_le_one_right γ_pos.le ht.2.le) 1) hu.le)

def Stable (P : Data) (rate : ℝ) : Prop :=
  (428/1000 < moment P.ν 1 ∧ moment P.ν 1 < 430/1000) ∧
  ∀ t ∈ Ico (0:ℝ) 1,
    Integrable (pointI t) P.joint ∧
    2*rate * (∫ z, pointI t z ∂P.joint) ≤ q * h t ∧
    Integrable (Data.pointJ t) P.joint ∧
    2*rate * (∫ z, Data.pointJ t z ∂P.joint) ≤ q * g t

end ThreeSat.Stability
