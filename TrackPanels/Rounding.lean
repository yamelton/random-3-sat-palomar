module
public import TrackPanels.Domain
import all TrackPanels.Domain
@[expose] public section


/-! Rational consequences of the checked integer interval operations. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {a b : I} {x y : ℚ}

theorem q_add (h : qEncloses a x) (t : qEncloses b y) :
    qEncloses (add a b) (x+y) := by
  apply q_of_real
  rw [Rat.cast_add]
  exact I.contains_add (contains_of_q h) (contains_of_q t)

theorem q_sub (h : qEncloses a x) (t : qEncloses b y) :
    qEncloses (sub a b) (x-y) := by
  apply q_of_real
  rw [Rat.cast_sub]
  exact I.contains_sub (contains_of_q h) (contains_of_q t)

theorem q_mul (h : qEncloses a x) (t : qEncloses b y) :
    qEncloses (mul a b) (x*y) := by
  apply q_of_real
  rw [Rat.cast_mul]
  exact I.contains_mul (contains_of_q h) (contains_of_q t)

theorem q_div (h : qEncloses a x) {n : ℕ} (hn : 0<n) :
    qEncloses (overNat a n) (x/n) := by
  apply q_of_real
  rw [Rat.cast_div,Rat.cast_natCast]
  exact I.contains_overNat (contains_of_q h) hn

theorem q_scale (h : qEncloses a x) (n : ℕ) :
    qEncloses (scale a n) (x*n) := by
  apply q_of_real
  rw [Rat.cast_mul,Rat.cast_natCast]
  exact I.contains_scale (contains_of_q h) n

theorem q_pow (h : qEncloses a x) (n : ℕ) :
    qEncloses (powI a n) (x^n) := by
  apply q_of_real
  rw [Rat.cast_pow]
  exact I.contains_powI (contains_of_q h) n

theorem q_valid (h : qEncloses a x) : ok a=true :=
  I.valid_of_contains (contains_of_q h)

theorem q_upper (h : ok a=true) : qEncloses (upperPt a) (qHi a) := by
  simp [qEncloses,qLo,qHi,upperPt,h]

theorem q_lower (h : ok a=true) : qEncloses (lowerPt a) (qLo a) := by
  simp [qEncloses,qLo,qHi,lowerPt,h]

theorem q_range (h : ok a=true) : qLo a ≤ qHi a :=
  (div_le_div_iff_of_pos_right unit_pos).mpr (Int.cast_le.mpr (of_decide_eq_true h))

theorem q_highest (h : ok a=true) : qEncloses a (qHi a) := ⟨q_range h,le_rfl⟩

theorem q_one : qEncloses one 1 :=
  q_of_real (by simpa [one] using I.contains_whole 1)

theorem q_zero : qEncloses zero 0 :=
  q_of_real (by simpa [zero] using I.contains_whole 0)

theorem q_capped (h : qEncloses a x) (l : 0≤x) (u : x≤1) :
    qEncloses (cap a 0 unit) x := by
  apply q_of_real
  apply I.contains_cap (contains_of_q h)
  · simpa using (show (0:ℝ)≤x by exact_mod_cast l)
  · simpa [I.unit_pos.ne'] using (show (x:ℝ)≤1 by exact_mod_cast u)

theorem q_capped_lower (h : qEncloses a x) :
    qLo (cap a 0 unit) ≤ max 0 x := by
  simp only [qLo,cap,q_valid h,if_true,Int.cast_max,Int.cast_zero,
    ← max_div_div_right unit_pos.le,zero_div]
  exact max_le_max le_rfl h.1

theorem q_capped_nonneg (h : qEncloses a x) : 0 ≤ (cap a 0 unit).lo := by
  simp [cap,q_valid h]

theorem q_negErr (h : x≤qHi a) (x0 : 0≤x) : qEncloses ⟨-a.hi,0⟩ (-x) := by
  simp only [qEncloses,qLo,qHi,Int.cast_neg,neg_div,Int.cast_zero,zero_div]
  exact ⟨neg_le_neg h,neg_nonpos.mpr x0⟩

theorem q_omitErr (h : 0≤qHi a) : qEncloses ⟨-a.hi,0⟩ 0 := by
  simpa only [neg_zero] using q_negErr h le_rfl

theorem q_le (h : a.lo ≤ b.lo) : qLo a ≤ qLo b :=
  (div_le_div_iff_of_pos_right unit_pos).mpr (Int.cast_le.mpr h)

end TrackPanels
