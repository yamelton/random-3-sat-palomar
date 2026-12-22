module
public import ThreeSat.Path.Radical
import all ThreeSat.Path.Radical
@[expose] public section


open Real MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

theorem diff_od (s : Couple) : diff s ≤ odds s :=
  le_mul_of_one_le_right (hn s) (one_le_mul_of_one_le_of_one_le (il _) (il _))

theorem radial_down (z : Joint) (s : Couple) : radial (down z s) ≤ odds (slot z.1 s) := by
  let t := down z s
  change radial t ≤ _
  have he : odds t = odds (slot z.1 s) * (t.1.val*t.2.val) :=
    od_dec_eq (legal z.2) (at_slot z s.1) (at_slot z s.2)
  have he' : (t.1.val-t.2.val)^2 ≤ odds (slot z.1 s) * (t.1.val*t.2.val) :=
    (diff_od t).trans he.le
  rcases t.1.2.1.eq_or_lt with h|h
  · rw [← h] at he'
    have h₀ : t.2.val = 0 := by nlinarith
    simpa [radial,← h,h₀] using on (slot z.1 s)
  apply le_of_mul_le_mul_right _ h
  exact (rad_mul t.1.2.1 t.2.2.1).trans (he'.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right h.le t.2.2.2.le) (on _)))

theorem radial_slot (v : Msg) (s : Couple) : radial (slot v s) = v.val*radial s := by
  change rad (s.1.val*v.val) (s.2.val*v.val) = _
  rw [mul_comm _ v.val,mul_comm _ v.val,rad_scale v.2.1]
  rfl

theorem radial_up (z : Joint) (s : Couple) :
    radial (up z s) ≤ 2*(z.1.val*radial s) + 2*odds (slot z.1 s) := by
  rw [← radial_slot]
  exact rad_inc (legal z.2) (at_slot z s.1) (at_slot z s.2)

theorem low_up (z : Joint) (s : Couple) :
    U z.2 ≤ (up z s).1.val := by
  have l := legal z.2
  have hz := at_slot z s.1
  apply (le_div_iff₀ (l.swap.denom hz)).mpr
  exact le_trans (mul_le_of_le_one_right l.left (sub_le_self _ (mul_nonneg l.right hz.1)))
    (le_add_of_nonneg_right (mul_nonneg l.free_pos.le hz.1))

def small (δ : ℝ) (p : Pair) : ℝ := if U p < δ then 1 else 0

@[fun_prop] theorem small_meas (δ : ℝ) : Measurable (small δ) := by
  unfold small
  exact Measurable.ite (measurableSet_lt U_measurable measurable_const)
    measurable_const measurable_const

theorem small_range (δ : ℝ) (p : Pair) : small δ p ∈ Icc (0:ℝ) 1 := by
  unfold small
  split <;> constructor <;> norm_num

theorem radial_both (P : Process) {δ : ℝ} (hδ : 0 < δ) (z : Joint) (s : Couple) :
    radial (up z s) + radial (down z s) ≤
      (2*radial s)*(z.1.val * small δ z.2) + ((3+δ⁻¹)*cost P s)*invGap z.1 := by
  have hh := slot_height P z.1 s
  have hl := radial_down z s
  have hi := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hδ.le)
  unfold small
  split
  · linarith only [radial_up z s,hh,hl,hi,mul_nonneg (inv_nonneg.mpr hδ.le) (on (slot z.1 s))]
  next h =>
    have h₀ : radial (up z s) * δ ≤ odds (slot z.1 s) := by
      refine le_trans (mul_le_mul_of_nonneg_left ((le_of_not_gt h).trans (low_up z s)) (rn _)) ?_
      exact (rad_mul (up z s).1.2.1 (up z s).2.2.1).trans
        ((diff_od _).trans (odds_up z s))
    have h₁ := (le_inv_mul_iff₀ hδ).mpr ((mul_comm _ _).le.trans h₀)
    linarith only [hi,h₁,hl,hh,on (slot z.1 s)]

end ThreeSat.Path
