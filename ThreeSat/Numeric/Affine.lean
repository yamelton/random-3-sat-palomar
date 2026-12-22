module
public import Mathlib
@[expose] public section


/-!
Enclosures by a plane on a square, with a uniform error. All numerical
operations use only integers, including signed Euclidean division. The two
formal coordinates stay correlated throughout an expression.
-/

namespace ThreeSat.Numeric

def scale : ℤ := 2^36

theorem scale_pos : 0 < scale := by decide
theorem scale_pos_real : (0:ℝ) < scale := by exact_mod_cast scale_pos

structure Plane where
  c : ℤ
  a : ℤ
  b : ℤ
  err : ℤ
  deriving Repr, Inhabited

namespace Plane

def const (k : ℤ) : Plane := ⟨k * scale, 0, 0, 0⟩
def rat (a b : ℤ) : Plane := ⟨(a * scale) / b, 0, 0, 1⟩
def radius (x : Plane) := |x.a| + |x.b| + x.err
def bound (x : Plane) := |x.c| + x.radius
def low (x : Plane) := x.c - x.radius
def high (x : Plane) := x.c + x.radius

instance : Add Plane := ⟨fun x y => ⟨x.c+y.c,x.a+y.a,x.b+y.b,x.err+y.err⟩⟩
instance : Neg Plane := ⟨fun x => ⟨-x.c,-x.a,-x.b,x.err⟩⟩
instance : Sub Plane := ⟨fun x y => x + (-y)⟩
instance : Mul Plane := ⟨fun x y =>
  ⟨(x.c*y.c)/scale, (x.a*y.c+x.c*y.a)/scale, (x.b*y.c+x.c*y.b)/scale,
    (|x.c| * y.err+|y.c| * x.err+x.radius*y.radius)/scale + 4⟩⟩

/-- Linearized quotient. Its accuracy affects only the size of the residual. -/
def guess (x y : Plane) : Plane :=
  let q := x.c * scale / y.c
  ⟨q, (x.a*scale - q*y.a)/y.c, (x.b*scale - q*y.b)/y.c, 0⟩

/-- Quotient for a true denominator at least 1/2. -/
def quot (x y : Plane) : Plane :=
  let q := x.guess y
  { q with err := 2*(x-q*y).bound }

def times (n : ℤ) (x : Plane) : Plane := ⟨n*x.c,n*x.a,n*x.b,|n| * x.err⟩

def val (x : Plane) (s t : ℝ) : ℝ := x.c + s*x.a + t*x.b

/-- The semantics uses unscaled real values. -/
def Tracks (s t : ℝ) (x : Plane) (X : ℝ) : Prop :=
  |X * (scale:ℝ) - x.val s t| ≤ x.err

theorem ediv_bound (a b : ℤ) (hb : 0 < b) :
    |(a:ℝ) - (↑(a / b) : ℝ) * b| ≤ b := by
  have h₁ : (↑(a / b):ℝ)*b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have h₂ : (a:ℝ) < (↑(a / b)+1 : ℝ) * b := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

variable {s t X Y : ℝ} {x y : Plane}

theorem tracks_const (s t : ℝ) (k : ℤ) : Tracks s t (const k) k := by
  simp [Tracks,const,val]

theorem tracks_rat (s t : ℝ) (a b : ℤ) (hb : 0 < b) :
    Tracks s t (rat a b) ((a:ℝ) / b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h := ediv_bound (a * scale) b hb
  simp only [Tracks,rat,val,Int.cast_zero,mul_zero,add_zero,Int.cast_one]
  rw [div_mul_eq_mul_div, div_sub' hb'.ne', abs_div, abs_of_pos hb',
    div_le_iff₀ hb', one_mul]
  simpa [mul_comm] using h

theorem Tracks.err (h : Tracks s t x X) : (0:ℝ) ≤ x.err := (abs_nonneg _).trans h

theorem Tracks.add (h : Tracks s t x X) (k : Tracks s t y Y) :
    Tracks s t (x+y) (X+Y) := by
  have he : (x+y).val s t = x.val s t + y.val s t := by
    change val ⟨_,_,_,_⟩ _ _ = _
    simp only [val, Int.cast_add]
    ring
  unfold Tracks
  rw [he, add_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add h k).trans_eq (Int.cast_add ..).symm)

theorem Tracks.neg (h : Tracks s t x X) : Tracks s t (-x) (-X) := by
  have he : (-x).val s t = -(x.val s t) := by
    change val ⟨_,_,_,_⟩ _ _ = _
    simp only [val, Int.cast_neg]
    ring
  unfold Tracks
  rw [he, neg_mul, neg_sub_neg, abs_sub_comm]
  exact h

theorem Tracks.sub (h : Tracks s t x X) (k : Tracks s t y Y) :
    Tracks s t (x-y) (X-Y) := by
  rw [sub_eq_add_neg X Y]
  exact h.add k.neg

theorem Tracks.smul (h : Tracks s t x X) (n : ℤ) : Tracks s t (times n x) (n*X) := by
  have he : (times n x).val s t = (n:ℝ)*x.val s t := by
    simp only [val,times,Int.cast_mul]
    ring
  unfold Tracks
  rw [he, mul_assoc, ← mul_sub, abs_mul]
  simpa only [times, Int.cast_mul, Int.cast_abs] using mul_le_mul_of_nonneg_left h (abs_nonneg (n:ℝ))

theorem unit_mul {z : ℝ} (hz : |z| ≤ 1) (a : ℝ) : |z*a| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hz

theorem Tracks.radius_le (h : Tracks s t x X) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |X * (scale:ℝ) - x.c| ≤ x.radius := by
  have e := (abs_add_le (s*x.a) (t*x.b)).trans (add_le_add (unit_mul hs _) (unit_mul ht _))
  have g := (abs_add_le ..).trans (add_le_add e h)
  simp only [radius, Int.cast_add, Int.cast_abs]
  convert g using 2
  unfold val
  ring

theorem Tracks.bound_le (h : Tracks s t x X) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |X * (scale:ℝ)| ≤ x.bound := by
  have h' := (abs_add_le ..).trans (add_le_add (le_refl |(x.c:ℝ)|) (h.radius_le hs ht))
  simpa only [bound,Int.cast_add,Int.cast_abs,add_sub_cancel] using h'

theorem Tracks.le (h : Tracks s t x X) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    X * (scale:ℝ) ≤ x.high := by
  rw [high,Int.cast_add]
  linarith only [(abs_le.mp (h.radius_le hs ht)).2]

theorem Tracks.ge (h : Tracks s t x X) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (x.low:ℝ) ≤ X * (scale:ℝ) := by
  rw [low, Int.cast_sub]
  linarith only [(abs_le.mp (h.radius_le hs ht)).1]

end Plane
end ThreeSat.Numeric
