module
public import ThreeSat.Stability.Enclose
import all ThreeSat.Stability.Enclose
@[expose] public section


/-! The certified inequalities on the unit square give separable majorants
on pairs of independent fields, without a lower bound on either field. -/

namespace ThreeSat.Stability

open Set

variable {U V u w : ℝ}

theorem norm_comm (U V : ℝ) : norm U V = norm V U := by unfold norm; ring

theorem norm_pos (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) : 0 < norm U V := by
  unfold norm
  nlinarith [mul_nonneg hU.1.le (sub_nonneg.mpr hV.2), hV.1]

theorem root_range (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) :
    root U V ∈ Ico (0:ℝ) 1 := by
  have hn := norm_pos hU hV
  refine ⟨div_nonneg (mul_nonneg hU.1.le (sub_nonneg.mpr hV.2)) hn.le,
    (div_lt_one hn).mpr ?_⟩
  unfold norm
  linarith [hV.1]

theorem free_eq (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) :
    free (root U V) (root V U) = U*V/norm U V := by
  unfold free root
  rw [norm_comm V U]
  field_simp [(norm_pos hU hV).ne']
  unfold norm
  ring

theorem free_pos (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) :
    0 < free (root U V) (root V U) := by
  rw [free_eq hU hV]
  exact div_pos (mul_pos hU.1 hV.1) (norm_pos hU hV)

theorem one_sub_root (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) :
    1 - root U V = V/norm U V := by
  unfold root
  field_simp [(norm_pos hU hV).ne']
  unfold norm
  ring

theorem free_ratio (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) :
    free (root U V) (root V U) / (1 - root U V) = U := by
  rw [free_eq hU hV, one_sub_root hU hV]
  field_simp [(norm_pos hU hV).ne',hV.1.ne']

namespace Check

noncomputable section

open ThreeSat.Numeric Plane

def left (x y : ℝ) := (1-x*y)/(1+y-x*y)
def right (x y : ℝ) := (1-x)*y/(1+y-x*y)

theorem region {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    1 ≤ 1+y-x*y ∧ left x y ∈ Icc (0:ℝ) 1 ∧ right x y ∈ Icc (0:ℝ) 1 := by
  have hm := mul_le_of_le_one_left hy.1 hx.2
  have h : 1 ≤ 1+y-x*y := by linarith
  have hp : 0 < 1+y-x*y := by linarith
  exact ⟨h, ⟨div_nonneg (by linarith [hy.2]) hp.le,(div_le_one hp).mpr (by linarith [hy.1])⟩,
    ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hy.1) hp.le,
      (div_le_one hp).mpr (by linarith)⟩⟩

def inequality (p : ℝ → ℝ → ℝ) (r : Row) (x y : ℝ) :=
  (denom:ℝ)*(p (left x y) (right x y) + p (right x y) (left x y)) ≤
    r.value x (x*y) (left x y) + r.value (x*y) x (right x y)

theorem sound {f : Plane → Plane → Plane} {p : ℝ → ℝ → ℝ} (hf : Fits f p) (r : Row) :
    Sound (test f r) (inequality p r) := by
  intro s t X Y x y hs ht hX hY hx hy h
  obtain ⟨hz,hl,hr⟩ := region hx hy
  have h₀ := one_ok s t
  have hV := hX.mul hY hs ht
  have hZ := (h₀.add hY).sub hV
  have hl' : 1/2 ≤ 1+Y-X*Y := by linarith
  have hu := (h₀.sub hV).quot hZ hs ht hl'
  have hw := ((h₀.sub hX).mul hY hs ht).quot hZ hs ht hl'
  have sum := ((hf hs ht hu hw hl hr).add (hf hs ht hw hu hr hl)).smul denom
  have du := dual_ok r hs ht hX hV hu
  have dw := dual_ok r hs ht hV hX hw
  exact sum.compare (du.add dw) hs ht (of_decide_eq_true h)

theorem ordered {p : ℝ → ℝ → ℝ} {r : Row}
    (h : ∀ {x y : ℝ}, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → inequality p r x y)
    (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) (hVU : V ≤ U) :
    (denom:ℝ)*(p (root U V) (root V U) + p (root V U) (root U V)) ≤
      r.value U V (root U V) + r.value V U (root V U) := by
  have hm := h (x := U) (y := V/U) ⟨hU.1.le,hU.2⟩
    ⟨div_nonneg hV.1.le hU.1.le, (div_le_one hU.1).mpr hVU⟩
  have he : 1+V/U-U*(V/U) = norm U V / U := by
    unfold norm
    field_simp [hU.1.ne']
  have el : left U (V/U) = root U V := by
    rw [left, he, mul_div_cancel₀ _ hU.1.ne', root]
    field_simp [hU.1.ne']
  have er : right U (V/U) = root V U := by
    rw [right, he, root, norm_comm V U]
    field_simp [hU.1.ne']
  rwa [inequality, el, er, mul_div_cancel₀ _ hU.1.ne'] at hm

theorem majorant {f : Plane → Plane → Plane} {p : ℝ → ℝ → ℝ} {r : Row} {depth : ℕ}
    (hf : Fits f p) (h : square (test f r) depth = true) : Majorizes p r := by
  intro U V hU hV
  rcases le_total V U with h'|h'
  · exact ordered (square_sound (sound hf r) h) hU hV h'
  · rw [add_comm (p _ _), add_comm (r.value _ _ _)]
    exact ordered (square_sound (sound hf r) h) hV hU h'

end
end Check

end ThreeSat.Stability
