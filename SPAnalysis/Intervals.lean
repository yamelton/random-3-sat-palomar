module
public import EndpointAudit.Interval
import all EndpointAudit.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section


/-! Real interpretations of the fixed-point dyadic endpoints used in the
actual numerical code. The basic rules below are universal kernel proofs. -/
noncomputable section
namespace SPA
namespace I

def lower (v : I) : ℝ := (v.lo : ℝ) / (unit : ℝ)
def upper (v : I) : ℝ := (v.hi : ℝ) / (unit : ℝ)
def Contains (v : I) (x : ℝ) : Prop := v.lower ≤ x ∧ x ≤ v.upper

theorem unit_pos : 0 < (unit : ℝ) := by
  have hu : (0 : ℤ) < unit := pow_pos (by decide : (0:ℤ)<2) bits
  exact_mod_cast hu

theorem valid_of_contains {v : I} {x : ℝ} (h : v.Contains x) : ok v = true := by
  have hh : (v.lo : ℝ) ≤ (v.hi : ℝ) := (div_le_div_iff_of_pos_right unit_pos).mp (h.1.trans h.2)
  exact decide_eq_true (by exact_mod_cast hh)

theorem ediv_real_le (a d : ℤ) (hd : 0 < d) : (↑(a / d) : ℝ) ≤ a/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).2
  exact_mod_cast Int.ediv_mul_le a hd.ne'

theorem real_le_ceilDiv (a d : ℤ) (hd : 0 < d) : a/(d:ℝ) ≤ (ceilDiv a d : ℝ) := by
  have hh := ediv_real_le (-a) d hd
  simp only [Int.cast_neg, neg_div] at hh
  simpa [ceilDiv] using neg_le_neg hh

theorem contains_rat (a d : ℤ) (hd : 0 < d) : (rat a d).Contains ((a:ℝ)/d) := by
  unfold Contains lower upper rat
  simp only [if_pos hd]
  constructor
  · apply (div_le_iff₀ unit_pos).2
    convert ediv_real_le (a*unit) d hd using 1
    push_cast
    ring
  · apply (le_div_iff₀ unit_pos).2
    convert real_le_ceilDiv (a*unit) d hd using 1
    push_cast
    ring

theorem contains_whole (a : ℤ) : (whole a).Contains (a:ℝ) := by
  simp [Contains, lower, upper, whole, unit_pos.ne']

theorem contains_add {a b : I} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (add a b).Contains (x+y) := by
  simpa [Contains, lower, upper, add, valid_of_contains hx, valid_of_contains hy, add_div]
    using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_neg {a : I} {x : ℝ} (h : a.Contains x) : (neg a).Contains (-x) := by
  simpa [Contains, lower, upper, neg, neg_div] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem contains_sub {a b : I} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (sub a b).Contains (x-y) := contains_add hx (contains_neg hy)

theorem contains_scale {a : I} {x : ℝ} (hx : a.Contains x) (n : ℕ) :
    (scale a n).Contains (x*n) := by
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  unfold Contains lower upper scale
  simp only [valid_of_contains hx,if_true,Int.cast_mul,Int.cast_natCast]
  constructor
  · calc _ = a.lower*n := by unfold lower; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hx.1 hp
  · calc _ ≤ a.upper*n := mul_le_mul_of_nonneg_right hx.2 hp
         _ = _ := by unfold upper; ring

theorem contains_overNat {a : I} {x : ℝ} (hx : a.Contains x) {n : ℕ} (hn : 0 < n) :
    (overNat a n).Contains (x/n) := by
  have hi : (0:ℤ) < n := by exact_mod_cast hn
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  unfold Contains lower upper overNat
  simp only [valid_of_contains hx,decide_eq_true hn,Bool.true_and,if_true]
  have fl := ediv_real_le a.lo n hi
  have ce := real_le_ceilDiv a.hi n hi
  simp only [Int.cast_natCast] at fl ce
  constructor
  · calc _ ≤ ((a.lo:ℝ)/n)/unit := (div_le_div_iff_of_pos_right unit_pos).2 fl
         _ = a.lower/n := by unfold lower; ring
         _ ≤ _ := (div_le_div_iff_of_pos_right hr).2 hx.1
  · calc _ ≤ a.upper/n := (div_le_div_iff_of_pos_right hr).2 hx.2
         _ = ((a.hi:ℝ)/n)/unit := by unfold upper; ring
         _ ≤ _ := (div_le_div_iff_of_pos_right unit_pos).2 ce

theorem contains_cap {a : I} {x : ℝ} (hx : a.Contains x) (l u : ℤ)
    (hl : (l:ℝ)/unit ≤ x) (hu : x ≤ (u:ℝ)/unit) : (cap a l u).Contains x := by
  unfold Contains lower upper cap
  simp only [valid_of_contains hx,if_true,Int.cast_max,Int.cast_min]
  rw [← max_div_div_right unit_pos.le,← min_div_div_right unit_pos.le]
  exact ⟨max_le hl hx.1,le_min hu hx.2⟩

theorem real_lt_of_below {a b : I} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y)
    (h : below a b = true) : x < y := by
  have hz : a.hi < b.lo := by simpa [below,valid_of_contains hx,valid_of_contains hy] using h
  exact hx.2.trans_lt (((div_lt_div_iff_of_pos_right unit_pos).2 (by exact_mod_cast hz)).trans_le hy.1)

theorem real_pos_of_pos {a : I} {x : ℝ} (hx : a.Contains x) (h : pos a = true) : 0 < x := by
  have hp : 0 < a.lo := by simpa [pos,valid_of_contains hx] using h
  exact (div_pos (by exact_mod_cast hp) unit_pos).trans_le hx.1

end I
end SPA
