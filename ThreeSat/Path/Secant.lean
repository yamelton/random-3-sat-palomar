module
public import ThreeSat.Path.Cost
import all ThreeSat.Path.Cost
@[expose] public section


open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

theorem inc_diff {u w x y : ℝ} (l : Legal u w) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    inc u w x - inc u w y = (x-y)*(1-u)*(1-w)/((1-w*x)*(1-w*y)) := by
  unfold inc free
  rw [div_sub_div _ _ (l.swap.denom hx).ne' (l.swap.denom hy).ne']
  ring

theorem dec_diff {u w x y : ℝ} (l : Legal u w) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    dec u x - dec u y = (y-x)*u*(1-u)/((1-u*x)*(1-u*y)) := by
  unfold dec
  rw [div_sub_div _ _ (l.denom hx).ne' (l.denom hy).ne']
  ring

variable (P : Process)

def left (z : Joint) (x : Msg) :=
  z.1.val * plusSlope (U z.2) (W z.2) (x.val*z.1.val) * height P (ups z x)
def right (z : Joint) (x : Msg) :=
  z.1.val * minusSlope (U z.2) (x.val*z.1.val) * height P (downs z x)

theorem at_slot (z : Joint) (x : Msg) : x.val*z.1.val ∈ Ico (0:ℝ) 1 :=
  at_message (Ico_subset_Icc_self x.property) z

theorem squares (z : Joint) (x : Msg) :
    left P z x ^ 2 + right P z x ^ 2 = Stability.test P.ctrl.f x z := by
  have hc : HasDerivAt (fun t : ℝ => t*z.1) (z.1:ℝ) x.val := by
    simpa only [one_mul] using (hasDerivAt_id' x.val).mul_const (z.1:ℝ)
  have ha := ((legal z.2).inc_deriv (at_slot z x)).comp x.val hc
  have hb := ((legal z.2).dec_deriv (at_slot z x)).comp x.val hc
  simp only [left,right,mul_pow,hs]
  rw [Stability.test,plus,minus]
  change _ = deriv (inc (U z.2) (W z.2) ∘ (fun t => t*z.1)) x.val ^ 2 *
    P.ctrl.f (ups z x) + deriv (dec (U z.2) ∘ (fun t => t*z.1)) x.val ^ 2 * P.ctrl.f (downs z x)
  rw [ha.deriv,hb.deriv]
  ring

theorem up_eq (z : Joint) (s : Couple) :
    cost P (up z s) = diff s * (left P z s.1 * left P z s.2) := by
  change (inc (U z.2) (W z.2) (s.1.val*z.1.val) -
    inc (U z.2) (W z.2) (s.2.val*z.1.val))^2 *
    (height P (ups z s.1)*height P (ups z s.2)) = _
  rw [inc_diff (legal z.2) (at_slot z _) (at_slot z _),← sub_mul]
  unfold diff left plusSlope
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

theorem down_eq (z : Joint) (s : Couple) :
    cost P (down z s) = diff s * (right P z s.1 * right P z s.2) := by
  change (dec (U z.2) (s.1.val*z.1.val) - dec (U z.2) (s.2.val*z.1.val))^2 *
    (height P (downs z s.1)*height P (downs z s.2)) = _
  rw [dec_diff (legal z.2) (at_slot z _) (at_slot z _),← sub_mul]
  unfold diff right minusSlope
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

theorem secant_aux (a b : ℝ) (s : Couple) :
    2*(diff s*(a*b)) ≤ cost P s * (a^2/P.ctrl.f s.1 + b^2/P.ctrl.f s.2) := by
  have ha := hp P s.1
  have hb := hp P s.2
  have hi : 2*(a*b) ≤ height P s.1*height P s.2 * (a^2/P.ctrl.f s.1 + b^2/P.ctrl.f s.2) := by
    rw [← hs,← hs]
    field_simp
    linarith only [sq_nonneg (a*height P s.2 - b*height P s.1)]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hi (hn s)]

theorem secant (z : Joint) (s : Couple) :
    cost P (up z s) + cost P (down z s) ≤
      cost P s/2 * (Stability.test P.ctrl.f s.1 z / P.ctrl.f s.1 + Stability.test P.ctrl.f s.2 z / P.ctrl.f s.2) := by
  have a := secant_aux P (left P z s.1) (left P z s.2) s
  have b := secant_aux P (right P z s.1) (right P z s.2) s
  rw [up_eq,down_eq,← squares P z s.1, ← squares P z s.2,add_div,add_div]
  linarith only [a,b]

end ThreeSat.Path
