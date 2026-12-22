module
public import ThreeSat.Blind.Geometric
import all ThreeSat.Blind.Geometric
@[expose] public section


/-! A bound on the transfer kernel, including the two ends of the
posterior interval. Only the prior fields enter the majorant. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {A B s t : ℝ} (ha : A ∈ Icc (0:ℝ) 1) (hb : B ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Ico (0:ℝ) 1)
include ha hb hs

theorem determinant_bound (j : Bool) :
    (1-s) * det j A B ^ 2 ≤ (den j A B s - num j A B s) * den j A B s ^ 2 := by
  rw [gap]
  have hw := sub_nonneg.mpr hs.2.le
  have ha0 := ha.1
  have hb0 := hb.1
  have hc := sub_nonneg.mpr hb.2
  have hd := sub_nonneg.mpr ha.2
  cases j
  · have hl : B ≤ den false A B s := le_add_of_nonneg_right (by positivity)
    have hr : A*(1-B)*(1-s) ≤ den false A B s := le_add_of_nonneg_left hb0
    have hu := mul_le_one₀ ha.2 hc (sub_le_self 1 hb0)
    calc
      _ = B * (A*(1-B)*(1-s)) * (A*(1-B)*B) := by simp [det]; ring
      _ ≤ B * den false A B s * den false A B s :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr hb0)
          ((mul_le_of_le_one_left hb0 hu).trans hl) (by positivity)
          (mul_nonneg hb0 (hb0.trans hl))
      _ = _ := by simp [pow_two,mul_assoc]
  · have hl : A ≤ den true A B s := le_add_of_nonneg_right (by positivity)
    calc
      _ = B*(1-s) * (B*A^2) := by simp [det]; ring
      _ ≤ B*(1-s) * den true A B s ^ 2 := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sq_nonneg _) hb.2).trans (pow_le_pow_left₀ ha0 hl 2))
        (by positivity)
      _ = _ := rfl

theorem mag_gap (j : Bool) (hp : 0 < B) :
    (1-s)*mag j A B s ≤ 1-arg j A B s := by
  have hd := den_pos ha hb hs hp j
  rw [mag,arg,← mul_div_assoc,show 1-num j A B s/den j A B s = (den j A B s-num j A B s)/den j A B s by rw [sub_div,div_self hd.ne']]
  rw [div_le_div_iff₀ (by positivity) hd]
  rw [pow_succ _ 2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (determinant_bound ha hb hs _) hd.le

theorem mag_le (j : Bool) (hst : s ≤ t) :
    (1-t)*mag j A B s ≤ 1 := by
  rcases hb.1.eq_or_lt with he|he
  · subst B; simp [mag,det]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hst 1) (mag_nn ha hb hs _)).trans
    ((mag_gap ha hb hs j he).trans (sub_le_self _ (arg_ok ha hb hs he _).1))

theorem mag_h_le (j : Bool) (hst : s ≤ t) :
    (1-t)*mag j A B s*h (arg j A B s) ≤ 2 := by
  rcases hb.1.eq_or_lt with he|he
  · subst B; simp [mag,det]
  have hh := arg_ok ha hb hs he j
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left hst 1) (mag_nn ha hb hs _)).trans
      (mag_gap ha hb hs j he)) (h_pos hh).le).trans ?_
  exact (mul_le_mul_of_nonneg_left (h_upper hh) (sub_nonneg.mpr hh.2.le)).trans_eq
    (mul_div_cancel₀ _ (sub_pos.mpr hh.2).ne')

omit ha hb in
theorem den_inv_le (ha : A ∈ Ioc (0:ℝ) 1) (hb : B ∈ Ioc (0:ℝ) 1) (j : Bool) :
    (den j A B s)⁻¹ ≤ A⁻¹ + B⁻¹ := by
  have hw := sub_nonneg.mpr hs.2.le
  have ha0 := ha.1
  have hb0 := hb.1
  have hc := sub_nonneg.mpr hb.2
  have hd := sub_nonneg.mpr ha.2
  cases j
  · exact le_add_of_nonneg_of_le (by positivity)
      (one_div_le_one_div_of_le hb0 (show B ≤ den false A B s from
        le_add_of_nonneg_right (by positivity)) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le)
  · exact le_add_of_le_of_nonneg
      (one_div_le_one_div_of_le ha0 (show A ≤ den true A B s from
        le_add_of_nonneg_right (by positivity)) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le)
      (by positivity)

theorem low_h_le (j : Bool) (hp : 0 < B) :
    h (arg j A B s) / den j A B s ≤ 2*(1-s)⁻¹ * B⁻¹ := by
  have hd := den_pos ha hb hs hp j
  have hw := sub_pos.mpr hs.2
  apply (div_le_div_of_nonneg_right (h_upper (arg_ok ha hb hs hp j)) hd.le).trans
  rw [show 2/(1-arg j A B s)/den j A B s = 2/((1-arg j A B s)*den j A B s) by simp only [div_eq_mul_inv,mul_inv]; ring]
  rw [arg,sub_mul,one_mul,div_mul_cancel₀ _ hd.ne',gap]
  have hl : B*(1-s) ≤ (if j then B*(1-s) else B) := by
    split
    · exact le_rfl
    exact mul_le_of_le_one_right hp.le (sub_le_self _ hs.1)
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl).trans_eq
    (by rw [div_eq_mul_inv,mul_inv]; ring)

end ThreeSat.Blind
