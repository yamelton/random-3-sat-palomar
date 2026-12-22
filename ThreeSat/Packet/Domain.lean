module
public import ThreeSat.Packet.Far
import all ThreeSat.Packet.Far
@[expose] public section


/-! The two rules approximate all four normalized kernels. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

theorem long_left (b : Bool) {x : ℝ} (hx : 56 ≤ x) :
    |deviation true left b x| ≤ fee true b := by
  have hp := left_cost form_left snug_left b (by linarith : 0 ≤ x)
  have he := hp.trans (mul_le_mul_of_nonneg_left (neg56 (by linarith : -x ≤ -56))
    (by norm_num))
  have hg : |desired true b x| ≤ 2/10^12 := by
    cases b
    · simp only [desired,if_true,Bool.false_eq_true,if_false,abs_neg]
      rw [abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ x) (exp_pos _).le)]
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/2)) (exp_pos (-x)).le
      rw [← exp_add] at hh
      linarith only [hh,neg28 (by linarith : x/2+-x ≤ -28),exp_pos (-x)]
    · simp only [desired,if_true,abs_le]
      have ht := (decay 36 (show -x*(2/3) ≤ -(36:ℕ) by norm_num; linarith)).trans
        (by norm_num : ((271/100:ℝ)^36)⁻¹ ≤ 1/10^15)
      constructor <;> linarith only [ht,neg56 (show -x ≤ -56 by linarith),
        exp_pos (-x),exp_pos (-x*(2/3))]
  rw [deviation,factor,if_pos rfl,one_mul]
  exact (abs_sub _ _).trans ((add_le_add he hg).trans (by cases b <;> norm_num [fee]))

theorem long_right (b : Bool) {x : ℝ} (hx : 26 ≤ x) :
    |deviation false right b x| ≤ fee false b := by
  have hn := neg26 (by linarith : -x ≤ -26)
  have hm := mul_self_le_mul_self (exp_pos _).le hn
  have hv := (right_cost form_right b (by linarith : 0 ≤ x))
  have hg : |desired false b x| ≤ 1/10^14 := by
    cases b
    · simp only [desired,Bool.false_eq_true,if_false]
      rw [abs_of_pos (by positivity)]
      exact hm.trans (by norm_num)
    · simp only [desired,Bool.false_eq_true,if_false,if_true]
      rw [abs_of_pos (by positivity)]
      exact (decay 36 (show -x*(3/2) ≤ -(36:ℕ) by norm_num; linarith)).trans (by norm_num)
  have hb : |factor false b x| ≤ 6/10^12*(6/10^12) := by
    cases b <;> simp only [factor,mode,Bool.false_eq_true,if_false,if_true]
    · rw [abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (hn.trans (by norm_num))).trans hm
    · rwa [abs_of_pos (by positivity)]
  rw [deviation]
  have hh := (abs_mul _ _).trans_le (mul_le_mul hb hv (abs_nonneg _) (by norm_num))
  exact (abs_sub _ _).trans ((add_le_add hh hg).trans (by cases b <;> norm_num [fee]))

theorem left_ok (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    |deviation true left b x| ≤ fee true b := by
  rcases le_total x 56 with h|h
  · exact small form_left passed_left b ⟨hx,by simpa [limit] using h⟩
  exact long_left b h

theorem right_ok (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    |deviation false right b x| ≤ fee false b := by
  rcases le_total x 26 with h|h
  · exact small form_right passed_right b ⟨hx,by simpa [limit] using h⟩
  exact long_right b h

end ThreeSat.Packet
