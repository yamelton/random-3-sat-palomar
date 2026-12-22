module
public import ThreeSat.Enclosure.Scale
import all ThreeSat.Enclosure.Scale
@[expose] public section


/-! Products and reciprocal bounds. The input of a reciprocal must
be bounded below by the least positive unit of the fixed point grid. -/
open Real Finset Set
open scoped Classical ComplexConjugate
noncomputable section

namespace ThreeSat.Enclosure


variable {a b : Box} {x y : ℝ}

theorem Holds.mul (h : Holds a x) (k : Holds b y) : Holds (a*b) (x*y) := by
  apply rounded pos
  rw [Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,magnitude,
    show x*y*D*D-a.mid*b.mid=a.mid*(y*D-b.mid)+(x*D-a.mid)*(y*D) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul h k.bound (abs_nonneg _) h.err

theorem Holds.pow (h : Holds a x) (n : ℕ) : Holds (a.pow n) (x^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Box.pow]
    split
    next he => subst n; simpa using one
    next he =>
      have hh := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide))
      split
      · conv_rhs => rw [show n=n/2+n/2 by omega,pow_add]
        exact hh.mul hh
      · conv_rhs => rw [show n=n/2+n/2+1 by omega,pow_succ,pow_add]
        exact (hh.mul hh).mul h

theorem tie {l u : ℤ} (hl : (l:ℝ) ≤ x*D) (hu : x*D ≤ (u:ℝ)) :
    Holds (Box.tie l u) x := by
  rw [Holds.iff]
  exact ⟨le_trans (by exact_mod_cast (show (Box.tie l u).lo ≤ l by
    unfold Box.tie Box.lo; dsimp; omega)) hl,
    hu.trans (by exact_mod_cast (show u ≤ (Box.tie l u).hi by
      unfold Box.tie Box.hi; dsimp; omega))⟩

theorem Holds.widen (h : Holds a x) (k : Holds b y) {z : ℝ} (hl : x ≤ z) (hu : z ≤ y) :
    Holds (Box.widen a b) z :=
  tie (h.low.trans (mul_le_mul_of_nonneg_right hl dpos.le))
    ((mul_le_mul_of_nonneg_right hu dpos.le).trans k.high)

theorem Holds.recip (h : Holds a x) (hx : 1 ≤ x*D) : Holds a.recip x⁻¹ := by
  have hw : 0 < x*D := zero_lt_one.trans_le hx
  have he : x⁻¹*D = (D:ℝ)^2/(x*D) := by
    have := pos_of_mul_pos_left hw dpos.le
    have := dpos
    field_simp
  have hn (n : ℤ) : 0 < max 1 n := by omega
  have hl := (floor_bounds (D^2) (hn a.hi)).1
  have hu := (floor_bounds (D^2) (hn a.lo)).2
  rw [Int.cast_pow] at hl hu
  apply tie <;> rw [he]
  · have hh : x*D ≤ (↑(max 1 a.hi):ℝ) := h.high.trans (by exact_mod_cast le_max_right _ _)
    exact ((le_div_iff₀ (hw.trans_le hh)).mpr hl).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hw hh)
  have hh : (↑(max 1 a.lo):ℝ) ≤ x*D := by rw [Int.cast_max,Int.cast_one]; exact max_le hx h.low
  have hp : (0:ℝ) < ↑(max 1 a.lo) := by exact_mod_cast hn a.lo
  rw [Int.cast_add,Int.cast_one]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hp hh).trans ((div_le_iff₀ hp).mpr hu)

theorem Holds.quot (h : Holds a x) (k : Holds b y) (hy : 1 ≤ y*D) :
    Holds (a.quot b) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.recip hy)

end ThreeSat.Enclosure

