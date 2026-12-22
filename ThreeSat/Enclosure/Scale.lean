module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import SatBall
import all SatBall
@[expose] public section


/-! Interpretation of the fixed point enclosures. -/
open Real Finset Set
open scoped Classical ComplexConjugate
noncomputable section

namespace ThreeSat.Enclosure


theorem pos : 0 < D := by unfold D; positivity
theorem dpos : 0 < (D:ℝ) := by exact_mod_cast pos
theorem magnitude (a : ℤ) : (mag a:ℝ) = |(a:ℝ)| := by
  rw [mag,Int.cast_max,Int.cast_neg,abs_eq_max_neg]

theorem floor_bounds (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (↑(a/b):ℝ)*b ≤ a ∧ (a:ℝ) ≤ ((↑(a/b):ℝ)+1)*b := by
  constructor
  · exact_mod_cast Int.ediv_mul_le a hb.ne'
  · exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

theorem rounded {r : ℝ} {a e b : ℤ} (hb : 0 < b) (h : |r*b-a| ≤ e) :
    |r-(↑(a/b):ℝ)| ≤ (↑(e/b+2):ℝ) := by
  have hw : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₀ := floor_bounds a hb
  have h₁ := floor_bounds e hb
  apply le_of_mul_le_mul_right _ hw
  rw [← abs_of_pos hw,← abs_mul,abs_of_pos hw,Int.cast_add,Int.cast_ofNat,abs_le]
  constructor <;> linarith only [h₀.1,h₀.2,h₁.2,(abs_le.mp h).1,(abs_le.mp h).2,hw]

def Holds (z : Box) (x : ℝ) : Prop := |x*D-z.mid| ≤ (z.err:ℝ)

variable {a b : Box} {x y : ℝ}

theorem Holds.iff : Holds a x ↔ (a.lo:ℝ) ≤ x*D ∧ x*D ≤ (a.hi:ℝ) := by
  rw [Holds,abs_le,Box.lo,Box.hi,Int.cast_sub,Int.cast_add]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem Holds.low (h : Holds a x) : (a.lo:ℝ) ≤ x*D := (Holds.iff.mp h).1
theorem Holds.high (h : Holds a x) : x*D ≤ (a.hi:ℝ) := (Holds.iff.mp h).2
theorem Holds.err (h : Holds a x) : 0 ≤ (a.err:ℝ) := (abs_nonneg _).trans h
theorem Holds.bound (h : Holds a x) : |x*D| ≤ (a.size:ℝ) := by
  rw [Box.size,Int.cast_add,magnitude,add_comm]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem tight (a : ℤ) : Holds ⟨a,0⟩ ((a:ℝ)/D) := by
  rw [Holds,div_mul_cancel₀ _ dpos.ne']; simp

theorem integer (a : ℤ) : Holds (Box.int a) a := by
  simp [Holds,Box.int]

theorem zero : Holds 0 0 := by simpa using! integer 0
theorem one : Holds 1 1 := by simpa using! integer 1

theorem Holds.neg (h : Holds a x) : Holds (-a) (-x) := by
  change |-x*D-((-a.mid:ℤ):ℝ)| ≤ (a.err:ℝ)
  rw [Int.cast_neg,show -x*(D:ℝ)- -↑a.mid= -(x*D-↑a.mid) by ring,abs_neg]
  exact h

theorem Holds.add (h : Holds a x) (k : Holds b y) : Holds (a+b) (x+y) := by
  change |(x+y)*D-((a.mid+b.mid:ℤ):ℝ)| ≤ (↑(a.err+b.err):ℝ)
  rw [Int.cast_add,Int.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h k)

theorem Holds.sub (h : Holds a x) (k : Holds b y) : Holds (a-b) (x-y) :=
  h.add k.neg

theorem Holds.scale (h : Holds a x) (v : ℤ) : Holds (a.scale v) (x*v) := by
  rw [Holds,Box.scale,Int.cast_mul,Int.cast_mul,magnitude,mul_right_comm,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem Holds.div (h : Holds a x) {d : ℤ} (hd : 0 < d) :
    Holds (a.div d) (x/d) := by
  have he : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  apply rounded hd
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ he]
  exact h

theorem rat (a : ℤ) {d : ℤ} (hd : 0 < d) : Holds (Box.rat a d) (a/d) :=
  (integer a).div hd

theorem Holds.grow (h : Holds a x) {d : ℤ} (he : |y-x| * D ≤ d) :
    Holds (a.grow d) y := by
  rw [Holds,Box.grow,Int.cast_add,add_comm (a.err:ℝ) (d:ℝ)]
  apply (abs_sub_le _ (x*D) _).trans
  rw [← sub_mul,abs_mul,abs_of_pos dpos]
  exact add_le_add he h
end ThreeSat.Enclosure
