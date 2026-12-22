module
public import ThreeSat.Path.Secant
import all ThreeSat.Path.Secant
@[expose] public section


/-!
The odds cost controls the squared log-gap change. A final step transfers
any two initial messages to a bound involving only the inverse moment.
-/

open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

def od (x y : ℝ) := (x-y)^2 * ((1-x)⁻¹*(1-y)⁻¹)

theorem od_nonneg {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) : 0 ≤ od x y :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hx.2.le))
    (inv_nonneg.mpr (sub_nonneg.mpr hy.2.le)))

theorem od_inc {u w x y : ℝ} (l : Legal u w) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    od (inc u w x) (inc u w y) ≤ od x y := by
  have he : od (inc u w x) (inc u w y) = od x y *
      ((1-w)/(1-w*x) * ((1-w)/(1-w*y))) := by
    unfold od
    rw [inc_diff l hx hy,l.one_inc hx,l.one_inc hy]
    field_simp [l.u_gap.ne',(l.swap.denom hx).ne',(l.swap.denom hy).ne']
  have hb {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (1-w)/(1-w*t) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg l.w_gap.le (l.swap.denom ht).le,(div_le_one (l.swap.denom ht)).mpr
      (sub_le_sub_left (mul_le_of_le_one_right l.right ht.2.le) _)⟩
  rw [he]
  exact mul_le_of_le_one_right (od_nonneg hx hy) (mul_le_one₀ (hb hx).2 (hb hy).1 (hb hy).2)

theorem od_dec_eq {u w x y : ℝ} (l : Legal u w) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    od (dec u x) (dec u y) = od x y * (dec u x * dec u y) := by
    unfold od
    rw [dec_diff l hx hy,l.one_dec hx,l.one_dec hy,← neg_sub x y]
    unfold dec
    field_simp [l.u_gap.ne',(l.denom hx).ne',(l.denom hy).ne',
      (sub_pos.mpr hx.2).ne',(sub_pos.mpr hy.2).ne']

theorem od_dec {u w x y : ℝ} (l : Legal u w) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    od (dec u x) (dec u y) ≤ od x y := by
  rw [od_dec_eq l hx hy]
  exact mul_le_of_le_one_right (od_nonneg hx hy)
    (mul_le_one₀ (l.dec_range hx).2.le (l.dec_range hy).1 (l.dec_range hy).2.le)

theorem odds_up (z : Joint) (s : Couple) : odds (up z s) ≤ odds (slot z.1 s) :=
  od_inc (legal z.2) (at_slot z s.1) (at_slot z s.2)
theorem odds_down (z : Joint) (s : Couple) : odds (down z s) ≤ odds (slot z.1 s) :=
  od_dec (legal z.2) (at_slot z s.1) (at_slot z s.2)

theorem mul_gap (x v : Msg) : invGap (strength (x,v)) ≤ invGap x :=
  inv_anti₀ (sub_pos.mpr x.2.2) (sub_le_sub_left (mul_le_of_le_one_right x.2.1 v.2.2.le) 1)

variable (P : Process)

theorem mul_height (x v : Msg) :
    invGap (strength (x,v)) ≤ height P x * Real.sqrt (invGap v) := by
  have h₁ := mul_gap x v
  have h₂ : invGap (strength (x,v)) ≤ invGap v := by
    rw [show strength (x,v) = strength (v,x) from Subtype.ext (mul_comm _ _)]
    exact mul_gap v x
  have h₃ := mul_le_mul (h₁.trans (P.ctrl.compare x x.property).1) h₂ (ip _).le (P.ctrl.positive x).le
  rw [← sq,← hs P x,← Real.sq_sqrt (ip v).le,← mul_pow] at h₃
  exact le_of_sq_le_sq h₃ (mul_nonneg (hp P x).le (Real.sqrt_nonneg _))

theorem slot_aux (v : Msg) (s : Couple) :
    diff (slot v s) ≤ diff s := by
  change (s.1.val*v.val - s.2.val*v.val)^2 ≤ _
  rw [← sub_mul,mul_pow]
  exact mul_le_of_le_one_right (hn s) (pow_le_one₀ v.2.1 v.2.2.le)

theorem slot_odds (v : Msg) (s : Couple) : odds (slot v s) ≤ odds s :=
  mul_le_mul (slot_aux v s) (mul_le_mul (mul_gap _ _) (mul_gap _ _) (ip _).le (ip _).le)
    (mul_nonneg (ip _).le (ip _).le) (hn _)

theorem slot_height (v : Msg) (s : Couple) : odds (slot v s) ≤ cost P s * invGap v := by
  have h₀ := mul_nonneg (hp P s.1).le (Real.sqrt_nonneg (invGap v))
  have h₁ := mul_le_mul (mul_height P s.1 v) (mul_height P s.2 v) (ip _).le h₀
  refine le_trans (mul_le_mul (slot_aux v s) h₁ (mul_nonneg (ip _).le (ip _).le) (hn s)) ?_
  rw [cost]
  linarith only [congrArg (fun x => diff s*(height P s.1*height P s.2)*x) (Real.sq_sqrt (ip v).le)]

end ThreeSat.Path
