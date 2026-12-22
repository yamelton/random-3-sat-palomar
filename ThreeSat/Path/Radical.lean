module
public import ThreeSat.Path.Odds
import all ThreeSat.Path.Odds
@[expose] public section


/-! Elementary square-root estimates including zero and arbitrarily small inputs. -/

open Real Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

def rad (x y : ℝ) := (√x-√y)^2

theorem rad_nonneg (x y : ℝ) : 0 ≤ rad x y := sq_nonneg _

theorem rad_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rad x y * (√x+√y)^2 = (x-y)^2 := by
  rw [rad,← mul_pow, mul_comm,← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]

theorem rad_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rad x y * x ≤ (x-y)^2 := by
  rw [← rad_eq hx hy]
  refine mul_le_mul_of_nonneg_left ?_ (rad_nonneg _ _)
  nlinarith only [Real.sq_sqrt hx,Real.sqrt_nonneg x,Real.sqrt_nonneg y]

theorem rad_scale {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) : rad (c*x) (c*y) = c*rad x y := by
  rw [rad,rad,Real.sqrt_mul hc,Real.sqrt_mul hc,← mul_sub,mul_pow,Real.sq_sqrt hc]

theorem rad_shift {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rad (c+x) (c+y) ≤ rad x y := by
  rcases hc.eq_or_lt with h|h
  · simp [← h]
  have h₀ : 0 < (√(c+x)+√(c+y))^2 := by positivity
  apply le_of_mul_le_mul_right _ h₀
  rw [rad_eq (by positivity) (by positivity), add_sub_add_left_eq_sub, ← rad_eq hx hy]
  refine mul_le_mul_of_nonneg_left ?_ (rad_nonneg _ _)
  exact pow_le_pow_left₀ (by positivity) (add_le_add (sqrt_le_sqrt (le_add_of_nonneg_left hc))
    (sqrt_le_sqrt (le_add_of_nonneg_left hc))) _

theorem rad_tri (x y z : ℝ) : rad x z ≤ 2*rad x y + 2*rad y z := by
  unfold rad
  linarith only [sq_nonneg (√x - 2*√y + √z)]

theorem rad_change {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hu : d ≤ b) :
    rad (d/a) (d/b) ≤ (a-b)^2*(a⁻¹*b⁻¹) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,rad_scale hd]
  refine (mul_le_mul_of_nonneg_right hu (rad_nonneg _ _)).trans ?_
  have h : b*rad a⁻¹ b⁻¹ = rad b a / a := by
    rw [rad,rad,sqrt_inv,sqrt_inv]
    have h₁ := sqrt_pos.mpr ha
    have h₂ := sqrt_pos.mpr hb
    field_simp
    rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
    ring
  rw [h,← neg_sub b a,neg_sq]
  have hi := rad_mul hb.le ha.le
  field_simp
  exact hi

theorem rad_inc {u w x y : ℝ} (l : Legal u w) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    rad (inc u w x) (inc u w y) ≤ 2*rad x y + 2*od x y := by
  let d := u+free u w*y
  let a := 1-w*x
  let b := 1-w*y
  have ha : 0 < a := l.swap.denom hx
  have hb : 0 < b := l.swap.denom hy
  have hd : 0 ≤ d := add_nonneg l.left (mul_nonneg l.free_pos.le hy.1)
  have he : d ≤ b := ((div_le_iff₀ hb).mp (l.inc_range hy).2.le).trans (one_mul _).le
  have h₁ : rad (inc u w x) (d/a) ≤ rad x y := by
    change rad ((u+free u w*x)/a) ((u+free u w*y)/a) ≤ _
    rw [div_eq_inv_mul,div_eq_inv_mul,rad_scale (inv_nonneg.mpr ha.le)]
    refine (mul_le_mul_of_nonneg_left (rad_shift l.left
      (mul_nonneg l.free_pos.le hx.1) (mul_nonneg l.free_pos.le hy.1)) (inv_nonneg.mpr ha.le)).trans ?_
    rw [rad_scale l.free_pos.le,← mul_assoc]
    refine mul_le_of_le_one_left (rad_nonneg _ _) ((inv_mul_le_iff₀ ha).mpr ?_)
    rw [mul_one]
    unfold free a
    linarith only [l.left, mul_le_of_le_one_right l.right hx.2.le]
  have h₂ : rad (d/a) (inc u w y) ≤ od x y := by
    refine (rad_change ha hb hd he).trans ?_
    have h₀ : (a-b)^2 ≤ (x-y)^2 := by
      rw [show a-b = -(w*(x-y)) by unfold a b; ring,neg_sq,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ l.right l.second.2.le)
    exact mul_le_mul h₀ (mul_le_mul
      (inv_anti₀ (sub_pos.mpr hx.2) (sub_le_sub_left (mul_le_of_le_one_left hx.1 l.second.2.le) _))
      (inv_anti₀ (sub_pos.mpr hy.2) (sub_le_sub_left (mul_le_of_le_one_left hy.1 l.second.2.le) _))
      (inv_nonneg.mpr hb.le) (inv_nonneg.mpr (sub_nonneg.mpr hx.2.le)))
      (mul_nonneg (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le)) (sq_nonneg _)
  linarith only [h₁,h₂,rad_tri (inc u w x) (d/a) (inc u w y)]

end ThreeSat.Path
