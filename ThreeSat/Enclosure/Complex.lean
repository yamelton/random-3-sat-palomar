module
public import ThreeSat.Enclosure.Algebra
import all ThreeSat.Enclosure.Algebra
@[expose] public section


/-! Complex numbers are enclosed in rectangles. -/
open Real Finset Set
open scoped Classical ComplexConjugate
noncomputable section

namespace ThreeSat.Enclosure


def Has (a : CBox) (z : ℂ) : Prop := Holds a.re z.re ∧ Holds a.im z.im

variable {a b : CBox} {z w : ℂ}

theorem c_one : Has 1 1 := ⟨one,zero⟩
theorem c_zero : Has 0 0 := ⟨zero,zero⟩

theorem Has.add (h : Has a z) (k : Has b w) : Has (a+b) (z+w) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Has.neg (h : Has a z) : Has (-a) (-z) := ⟨h.1.neg,h.2.neg⟩
theorem Has.sub (h : Has a z) (k : Has b w) : Has (a-b) (z-w) := h.add k.neg

theorem Has.mul (h : Has a z) (k : Has b w) : Has (a*b) (z*w) := by
  refine ⟨?_,?_⟩
  · rw [Complex.mul_re]
    exact (h.1.mul k.1).sub (h.2.mul k.2)
  rw [Complex.mul_im,add_comm]
  exact (h.2.mul k.1).add (h.1.mul k.2)

theorem Has.div (h : Has a z) {d : ℤ} (hd : 0 < d) :
    Has (a.div d) (z/d) := by
  rw [← Complex.ofReal_intCast]
  rw [Has,Complex.div_ofReal_re,Complex.div_ofReal_im]
  exact ⟨h.1.div hd,h.2.div hd⟩

theorem Has.grow (h : Has a z) {d : ℤ} (he : ‖w-z‖*D ≤ d) :
    Has (a.grow d) w := by
  exact ⟨h.1.grow ((mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (w-z)) dpos.le).trans he),
    h.2.grow ((mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (w-z)) dpos.le).trans he)⟩

theorem Has.pow (h : Has a z) (n : ℕ) : Has (a.pow n) (z^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [CBox.pow]
    split
    next he => subst n; simpa using c_one
    next he =>
      have hh := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide))
      split
      · conv_rhs => rw [show n=n/2+n/2 by omega,pow_add]
        exact hh.mul hh
      · conv_rhs => rw [show n=n/2+n/2+1 by omega,pow_succ,pow_add]
        exact (hh.mul hh).mul h

end ThreeSat.Enclosure

