module
public import TrackStability.Arithmetic
import all TrackStability.Arithmetic
public import ThreeSat.Numeric.Square
import all ThreeSat.Numeric.Square
@[expose] public section


/-! The signed-pair representation of the published plane calculation. -/
namespace TrackStability

open ThreeSat.Numeric

def Z.trunc (x : Z) := x.byNat 68719476736

@[simp] theorem Z.val_trunc (x : Z) : x.trunc.val = x.val / scale := by
  rw [Z.trunc,Z.val_byNat]
  rfl

structure Box where
  c : Z
  a : Z
  b : Z
  e : ℕ

namespace Box
def s := 68719476736
def const (k : ℤ) := Box.mk ((Z.int k).smul s) (.pos 0) (.pos 0) 0
def rad (x : Box) := x.a.mag + x.b.mag + x.e
def bound (x : Box) := x.c.mag + x.rad
instance : Add Box := ⟨fun x y => ⟨x.c.add y.c,x.a.add y.a,x.b.add y.b,x.e+y.e⟩⟩
instance : Sub Box := ⟨fun x y => ⟨x.c.add y.c.minus,x.a.add y.a.minus,x.b.add y.b.minus,x.e+y.e⟩⟩
instance : Mul Box := ⟨fun x y =>
  ⟨(x.c.mul y.c).trunc, ((x.a.mul y.c).add (x.c.mul y.a)).trunc,
    ((x.b.mul y.c).add (x.c.mul y.b)).trunc,
    (x.c.mag * y.e+y.c.mag * x.e+x.rad*y.rad)/s + 4⟩⟩

def guess (x y : Box) :=
  let q := (x.c.smul s).quot y.c
  Box.mk q (((x.a.smul s).add (q.mul y.a).minus).quot y.c)
    (((x.b.smul s).add (q.mul y.b).minus).quot y.c) 0

def quot (x y : Box) :=
  let q := x.guess y
  { q with e := 2*(x-q*y).bound }

def times (n : ℕ) (x : Box) := Box.mk (x.c.smul n) (x.a.smul n) (x.b.smul n) (n*x.e)

end Box

namespace Box

def val (x : Box) : Plane := ⟨x.c.val,x.a.val,x.b.val,x.e⟩

@[simp] theorem s_eq : (s:ℤ) = scale := by rfl

@[simp] theorem val_const (k : ℤ) : (const k).val = Plane.const k := by
  simp [val,const,Plane.const]

@[simp] theorem val_rad (x : Box) : (x.rad:ℤ) = x.val.radius := by
  simp [val,rad,Plane.radius]

@[simp] theorem val_bound (x : Box) : (x.bound:ℤ) = x.val.bound := by
  simp only [bound,Int.natCast_add,Z.val_mag,val_rad]
  rfl

@[simp] theorem val_add (x y : Box) : (x+y).val = x.val+y.val := by
  change Plane.mk (x.c.add y.c).val (x.a.add y.a).val (x.b.add y.b).val ↑(x.e+y.e) = _
  simp only [Z.val_add,Int.natCast_add]
  rfl

@[simp] theorem val_sub (x y : Box) : (x-y).val = x.val-y.val := by
  change Plane.mk (x.c.add y.c.minus).val (x.a.add y.a.minus).val
    (x.b.add y.b.minus).val ↑(x.e+y.e) = _
  simp only [Z.val_add,Z.val_minus,Int.natCast_add]
  rfl

@[simp] theorem val_mul (x y : Box) : (x*y).val = x.val*y.val := by
  change Plane.mk (x.c.mul y.c).trunc.val ((x.a.mul y.c).add (x.c.mul y.a)).trunc.val
    ((x.b.mul y.c).add (x.c.mul y.b)).trunc.val
    ↑((x.c.mag * y.e+y.c.mag * x.e+x.rad*y.rad)/s + 4) = _
  simp only [Z.val_trunc,Z.val_mul,Z.val_add,Int.natCast_add,Int.natCast_ediv,
    Int.natCast_mul,Z.val_mag,val_rad,s_eq]
  rfl

@[simp] theorem val_guess (x y : Box) : (x.guess y).val = x.val.guess y.val := by
  simp only [guess,val,Z.val_quot,Z.val_smul,Z.val_minus,Z.val_add,Z.val_mul,s_eq,
    Plane.guess,sub_eq_add_neg,Int.natCast_zero]

theorem val_e (q : Box) (e : ℕ) :
    ({ q with e := e } : Box).val = { q.val with err := e } := rfl

@[simp] theorem val_quot (x y : Box) : (x.quot y).val = x.val.quot y.val := by
  simp only [quot,val_e,Int.natCast_mul,Nat.cast_ofNat,val_bound,val_sub,val_mul,val_guess,
    Plane.quot]

@[simp] theorem val_times (n : ℕ) (x : Box) : (times n x).val = Plane.times n x.val := by
  simp only [times,val,Z.val_smul,Int.natCast_mul,Plane.times,abs_of_nonneg (Int.natCast_nonneg n)]
  rw [mul_comm x.c.val,mul_comm x.a.val,mul_comm x.b.val]

theorem check_iff (x : Box) : x.c.check x.rad = true ↔ 0 ≤ x.val.low := by
  rw [Z.check_iff,val_rad,Plane.low,sub_nonneg]
  rfl

end Box

end TrackStability
