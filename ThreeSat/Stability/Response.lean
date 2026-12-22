module
public import ThreeSat.Stability.Second
import all ThreeSat.Stability.Second
@[expose] public section


/-! The two fractional linear maps along a path. -/

open Set
noncomputable section

namespace ThreeSat.Stability

def plusSlope (u w z : ℝ) := (1-u)*(1-w)/(1-w*z)^2
def minusSlope (u z : ℝ) := -(u*(1-u))/(1-u*z)^2

def plusGain (u w z : ℝ) := plusSlope u w z ^ 2 * h (inc u w z)
def minusGain (u z : ℝ) := minusSlope u z ^ 2 * h (dec u z)

namespace Legal

variable {u w : ℝ} (l : Legal u w) {z : ℝ}
include l

theorem denom (hz : z ∈ Ico (0:ℝ) 1) : 0 < 1-u*z :=
  sub_pos.mpr (mul_mem l.first (Ico_subset_Icc_self hz)).2

theorem one_inc (hz : z ∈ Ico (0:ℝ) 1) :
    1-inc u w z = (1-u)*(1-z)/(1-w*z) := by
  unfold inc free
  rw [sub_div' (l.swap.denom hz).ne']
  ring

theorem one_dec (hz : z ∈ Ico (0:ℝ) 1) : 1-dec u z = (1-u)/(1-u*z) := by
  unfold dec
  rw [sub_div' (l.denom hz).ne']
  ring

theorem inc_range (hz : z ∈ Ico (0:ℝ) 1) : inc u w z ∈ Ico (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg l.left (mul_nonneg l.free_pos.le hz.1))
    (l.swap.denom hz).le,sub_pos.mp ?_⟩
  rw [l.one_inc hz]
  exact div_pos (mul_pos l.u_gap (sub_pos.mpr hz.2)) (l.swap.denom hz)

theorem dec_range (hz : z ∈ Ico (0:ℝ) 1) : dec u z ∈ Ico (0:ℝ) 1 := by
  refine ⟨div_nonneg (mul_nonneg l.left (sub_nonneg.mpr hz.2.le))
    (l.denom hz).le,sub_pos.mp ?_⟩
  rw [l.one_dec hz]
  exact div_pos l.u_gap (l.denom hz)

theorem inc_deriv (hz : z ∈ Ico (0:ℝ) 1) :
    HasDerivAt (inc u w) (plusSlope u w z) z := by
  have he := ((hasDerivAt_const z u).add ((hasDerivAt_id' z).const_mul (free u w))).div
    ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id' z).const_mul w)) (l.swap.denom hz).ne'
  convert! he using 1
  simp only [Pi.sub_apply,Pi.add_apply,plusSlope,free]
  ring

theorem dec_deriv (hz : z ∈ Ico (0:ℝ) 1) :
    HasDerivAt (dec u) (minusSlope u z) z := by
  have he := (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id' z)).const_mul u).div
    ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id' z).const_mul u)) (l.denom hz).ne'
  convert! he using 1
  simp only [Pi.sub_apply,minusSlope]
  ring

theorem plus_eq (hz : z ∈ Ico (0:ℝ) 1) :
    plusGain w u z =
      base₁ u w * (((1/(1-u*z)^2)/(1-d u w*z))/(1-z)) := by
  have he : 1-γ*inc w u z = (1-γ*w)*(1-d u w*z)/(1-u*z) := by
    unfold inc d free
    rw [mul_div_assoc', sub_div' (l.denom hz).ne']
    congr 1
    field_simp [l.swap.denγ_pos.ne']
    ring
  rw [plusGain,h,l.swap.one_inc hz, he,plusSlope,base₁]
  have hw := l.w_gap
  have hu := l.u_gap
  have hh := l.denom hz
  generalize 1-u*z = x at *
  generalize 1-w = y at *
  generalize 1-u = v at *
  field_simp

theorem minus_eq (hz : z ∈ Ico (0:ℝ) 1) :
    minusGain u z = base₂ u * ((1/(1-u*z)^2)/(1-e u*z)) := by
  have he : 1-γ*dec u z = (1-γ*u)*(1-e u*z)/(1-u*z) := by
    unfold dec e
    rw [mul_div_assoc', sub_div' (l.denom hz).ne']
    congr 1
    have hu : 0 < 1-u*γ := by rw [mul_comm]; exact l.denγ_pos
    field_simp [l.denγ_pos.ne',hu.ne']
    ring
  rw [minusGain,h,l.one_dec hz,he,minusSlope,base₂]
  have hu := l.u_gap
  have hh := l.denom hz
  generalize 1-u*z = x at *
  generalize 1-u = v at *
  field_simp

theorem B_sum (hz : z ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => B j u w*z^j) (plusGain w u z + minusGain u z) := by
  rw [l.plus_eq hz, l.minus_eq hz]
  have hp := prefix_sum l.first l.d_range hz
  have hm := term_sum l.first l.e_range (Ico_subset_Icc_self hz)
  apply ((hp.mul_left (base₁ u w)).add (hm.mul_left (base₂ u))).congr_fun
  intro j
  unfold B
  ring

end Legal

theorem h_pos {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : 0 < h z :=
  one_div_pos.mpr (mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr
    (mul_mem ⟨γ_pos.le,γ_lt_one⟩ (Ico_subset_Icc_self hz)).2))

theorem g_pos {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 < g z :=
  one_div_pos.mpr (sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ hz).2)

end ThreeSat.Stability
