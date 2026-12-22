module
public import ThreeSat.Survey.Balance
import all ThreeSat.Survey.Balance
public import ThreeSat.Path.Main
import all ThreeSat.Path.Main
@[expose] public section


/-! A bounded uniform continuity cost for the edge channel in the
two-point metric used for path sums. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path
def rest (t p : Rate) := (1-p.val) / gap t p

theorem rest_pos (t p : Rate) : 0 < rest t p :=
  div_pos (sub_pos.mpr p.2.2) (gap_pos _ _)

theorem rest_le (t p : Rate) : rest t p ≤ 1 :=
  (div_le_one (gap_pos _ _)).mpr (sub_le_sub_left (mul_le_of_le_one_left p.2.1 t.2.2.le) _)

theorem rad_bound {a b d : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (h : b ≤ a) (hh : a-b ≤ a*d) : rad a b ≤ d^2 := by
  by_cases hb : 0 ≤ b
  · apply le_of_mul_le_mul_right _ ha
    refine (rad_mul ha.le hb).trans ((pow_le_pow_left₀ (sub_nonneg.mpr h) hh 2).trans ?_)
    rw [mul_pow,mul_comm (a^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ha.le hu (by decide)) (sq_nonneg _)
  have he : 1 ≤ d := by nlinarith
  rw [rad,sqrt_eq_zero_of_nonpos (le_of_not_ge hb),sub_zero,sq_sqrt ha.le]
  nlinarith

theorem relative_log {p q : Rate} (h : p.val ≤ q.val) (t : Rate) :
    rad (rest t p) (rest t q) ≤ logCost (p,q) ∧
    rad (rest p t) (rest q t) ≤ logCost (p,q) := by
  let d := logGap q - logGap p
  have hp := sub_pos.mpr p.2.2
  have hq := sub_pos.mpr q.2.2
  have ht := sub_pos.mpr t.2.2
  have he : (q.val-p.val)/(1-p.val) ≤ d := by
    have hh := log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hh
    have he : (q.val-p.val)/(1-p.val) = 1 - (1-q.val)/(1-p.val) := by field_simp; ring
    rw [he]; unfold d logGap; linarith
  have hh : gap t q ≤ gap t p := sub_le_sub_left (mul_le_mul_of_nonneg_left h t.2.1) _
  have hx : (1-q.val)*gap t p ≤ (1-p.val)*gap t q := by
    unfold gap; nlinarith only [mul_nonneg (sub_nonneg.mpr h) ht.le]
  have hu : rest t q ≤ rest t p := (div_le_div_iff₀ (gap_pos _ _) (gap_pos _ _)).mpr hx
  have hv : rest p t ≤ rest q t := by
    unfold rest; rw [gap_flip p,gap_flip q]
    exact div_le_div_of_nonneg_left ht.le (gap_pos _ _) hh
  have ho : logCost (p,q) = d^2 := by
    unfold logCost d
    rw [← neg_sub,neg_sq]
  rw [ho]
  constructor
  · refine rad_bound (rest_pos _ _) (rest_le _ _) hu
      (le_trans ?_ (mul_le_mul_of_nonneg_left he (rest_pos _ _).le))
    have hj := div_le_div_of_nonneg_left hq.le (gap_pos _ _) hh
    unfold rest
    refine le_trans (sub_le_sub_left hj _) ?_
    field_simp [(gap_pos t p)]
    exact le_of_eq (by ring)
  · rw [show rad (rest p t) (rest q t) = rad (rest q t) (rest p t) by
      unfold rad; rw [← neg_sub,neg_sq]]
    refine rad_bound (rest_pos _ _) (rest_le _ _) hv
      (le_trans ?_ (mul_le_mul_of_nonneg_left he (rest_pos _ _).le))
    unfold rest
    rw [gap_flip q,gap_flip p]
    field_simp [(gap_pos t p),(gap_pos t q)]
    rw [mul_sub (gap t q),mul_one_div,mul_one_div,div_self (gap_pos _ _).ne',sub_mul,one_mul,
      div_mul_eq_mul_div,sub_le_comm,sub_sub_sub_cancel_right,le_div_iff₀ (gap_pos _ _)]
    nlinarith only [hx]

theorem rad_rest (t p q : Rate) :
    rad (rest t p) (rest t q) ≤ logCost (p,q) ∧
    rad (rest p t) (rest q t) ≤ logCost (p,q) := by
  rcases le_total p.val q.val with h|h
  · exact relative_log h t
  have hh := relative_log h t
  simp only [rad,logCost] at hh ⊢
  rw [← neg_sub (√(rest t q)),← neg_sub (√(rest q t)),← neg_sub (logGap q),
    neg_sq,neg_sq,neg_sq]
  exact hh

def clip (s : Couple) := min 1 (distance s)
theorem clip_ok (s : Couple) : Valid (clip s) :=
  ⟨le_min zero_le_one (distance_nonneg _),min_le_left _ _⟩

theorem hel_edge (b : Bool) (t p q : Rate) :
    (edge b t p).hellinger (edge b t q) ≤ 3 * clip (p,q) := by
  rw [clip,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  refine le_min ((Law.hellinger_le_two _ _).trans (by norm_num)) ?_
  have h := rad_rest t p q
  have hu (x : Rate) : (edge b t x).atom (into b) = x.val * rest x t := by
    rw [into_atom,rest,gap_flip x,mul_div_assoc',mul_comm (x.val)]
  have he : (edge b t p).hellinger (edge b t q) =
      rad (rest t p) (rest t q) + rad (p.val*rest p t) (q.val*rest q t) := by
    have hs : ({out b,into b,.C} : Finset State) = univ := by
      ext s; cases b <;> cases s <;> simp [into,out]
    have ho : out b ∉ ({into b,.C} : Finset State) := by cases b <;> simp [out,into]
    have hi : into b ∉ ({State.C} : Finset State) := by cases b <;> simp [out,into]
    rw [Law.hellinger,Law.contrast_on _ _ (by simp [hel]) (subset_univ _) (subset_univ _),
      ← hs,sum_insert ho,sum_insert hi,sum_singleton,hu,hu,out_atom,out_atom,free_atom,free_atom]
    change rad _ _ + (rad _ _ + rad _ _) = _
    simp only [mul_div_assoc,rad_scale t.2.1,rad_scale (sub_nonneg.mpr t.2.2.le)]
    unfold rest
    ring
  have hh := rad_tri (p.val*rest p t) (p.val*rest q t) (q.val*rest q t)
  rw [rad_scale p.2.1,mul_comm p.val (rest q t),mul_comm q.val,rad_scale (rest_pos _ _).le] at hh
  rw [mul_comm (rest q t) q.val] at hh
  rw [he,distance]
  change _ ≤ 3*(logCost (p,q)+rad p.val q.val)
  linarith only [h.1,h.2,hh,rad_nonneg p.val q.val,
    mul_le_of_le_one_left (rad_nonneg (rest p t) (rest q t)) p.2.2.le,
    mul_le_of_le_one_left (rad_nonneg p.val q.val) (rest_le q t)]

end ThreeSat.Survey
