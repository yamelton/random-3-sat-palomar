module
public import ThreeSat.Stability.Main
import all ThreeSat.Stability.Main
@[expose] public section


/-! A contraction certificate with a free weight and any constant below
one. Normalize the lower comparison constant to one. The operator tests
are integrable at each input. No global measurability of the weight is
needed. -/
open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

def test (f : ℝ → ℝ) (t : ℝ) (z : Joint) :=
  deriv (plus z) t ^ 2 * f (plus z t) + deriv (minus z) t ^ 2 * f (minus z t)

structure Witness (P : Data) (rate : ℝ) where
  f : ℝ → ℝ
  K : ℝ
  Kpos : 0 < K
  compare : ∀ t ∈ Ico (0:ℝ) 1, (1-t)⁻¹ ≤ f t ∧ f t ≤ (2*K)*(1-t)⁻¹
  speed : ℝ
  minSpeed : q ≤ speed
  maxSpeed : speed < 1
  I : ∀ t ∈ Ico (0:ℝ) 1, Integrable (test f t) P.joint ∧
     2*rate * (∫ z, test f t z ∂P.joint) ≤ speed * f t
  J : ∀ t ∈ Ico (0:ℝ) 1, Integrable (Data.pointJ t) P.joint ∧
     2*rate * (∫ z, Data.pointJ t z ∂P.joint) ≤ speed * g t

def Flexible (P : Data) (rate : ℝ) : Prop :=
  (428/1000 < moment P.ν 1 ∧ moment P.ν 1 < 430/1000) ∧ Nonempty (Witness P rate)

theorem Stable.flexible {P : Data} {rate : ℝ} (hs : Stable P rate) :
    Flexible P rate := by
  refine ⟨hs.1, ⟨⟨h,1,one_pos,?_,q,le_rfl,q_lt_one,?_,?_⟩⟩⟩
  · intro t ht
    exact ⟨(h_compare ht).1,(h_compare ht).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num [γ]) (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le)))⟩
  · exact fun t ht => ⟨(hs.2 t ht).1,(hs.2 t ht).2.1⟩
  · exact fun t ht => (hs.2 t ht).2.2

namespace Witness
variable {P : Data} {rate : ℝ} (w : Witness P rate)

theorem positive (x : Msg) : 0 < w.f x :=
  (inv_pos.mpr (sub_pos.mpr x.2.2)).trans_le (w.compare x x.2).1

theorem speed_pos : 0 < w.speed := q_pos.trans_le w.minSpeed

end Witness

end ThreeSat.Stability
