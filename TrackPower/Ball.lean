module
public import TrackStability.Arithmetic
import all TrackStability.Arithmetic
public import SatBall
import all SatBall
@[expose] public section


/-! Exact fixed-point ball arithmetic with natural number primitives.
`B` holds an unrestricted signed centre. `Q` holds a magnitude with
a sign fixed by the expression. No claim about the endpoints is needed. -/
namespace TrackPower
open ThreeSat.Enclosure TrackStability
set_option maxHeartbeats 1500000

def d : ℕ := 2^260

@[simp] theorem cast_d : (d : ℤ) = D := by norm_num [D, d]
theorem mag_abs (x : ℤ) : mag x = |x| := abs_eq_max_neg.symm

structure B where
  c : Z
  e : ℕ

namespace B

def val (x : B) : Box := ⟨x.c.val,x.e⟩
def nat (m : ℕ) := B.mk (.pos (m*d)) 0
def one := nat 1
def zero := nat 0
def add (x y : B) := B.mk (x.c.add y.c) (x.e+y.e)
def neg (x : B) := B.mk x.c.minus x.e
def sub (x y : B) := x.add y.neg
def size (x : B) := x.c.mag+x.e
def mul (x y : B) := B.mk ((x.c.mul y.c).byNat d)
  ((x.c.mag*y.e+x.e*y.size)/d + 2)
def scale (x : B) (k : ℕ) := B.mk (x.c.smul k) (x.e*k)
def div (x : B) (k : ℕ) := B.mk (x.c.byNat k) (x.e/k + 2)
def grow (x : B) (k : ℕ) := B.mk x.c (x.e+k)
def rat (a : Z) (k : ℕ) := (B.mk (a.smul d) 0).div k
def series (x : B) : ℕ → B × B
  | 0 => (one,zero)
  | j+1 =>
    let a := series x j
    (((a.1.mul x).div (j+1)),a.2.add a.1)
def square (x : B) : ℕ → B
  | 0 => x
  | j+1 =>
    let t := square x j
    t.mul t
def evalExp (x : B) :=
  let v := x.div (2^26)
  square ((series v 20).2.grow 1) 26

@[simp] theorem val_nat (n : ℕ) : (nat n).val = Box.int n := by
  simp [val,nat,Box.int]
@[simp] theorem val_zero : zero.val = 0 := val_nat 0
@[simp] theorem val_one : one.val = 1 := val_nat 1
@[simp] theorem val_neg (x : B) : x.neg.val = -x.val := by
  simp only [val,neg,Z.val_minus]
  rfl
@[simp] theorem val_add (x y : B) : (x.add y).val = x.val+y.val := by
  simp only [val,add,Z.val_add,Int.natCast_add]
  rfl
@[simp] theorem val_sub (x y : B) : (x.sub y).val = x.val-y.val := by
  rw [sub,val_add,val_neg]
  rfl
@[simp] theorem val_size (x : B) : (x.size:ℤ) = x.val.size := by
  simp [size,Box.size,mag_abs,val]
@[simp] theorem val_mul (x y : B) : (x.mul y).val = x.val*y.val := by
  change _ = Box.mk (x.c.val*y.c.val/D) ((mag x.c.val*y.e+x.e*y.val.size)/D+2)
  simp [val,mul,mag_abs,Box.size,size]
@[simp] theorem val_scale (x : B) (k : ℕ) : (x.scale k).val = x.val.scale k := by
  simp [val,scale,Box.scale,mag_abs]
@[simp] theorem val_div (x : B) (k : ℕ) : (x.div k).val = x.val.div k := by
  simp [val,div,Box.div]
@[simp] theorem val_grow (x : B) (k : ℕ) : (x.grow k).val = x.val.grow k := by
  simp [val,grow,Box.grow]
@[simp] theorem val_rat (a : Z) (k : ℕ) : (rat a k).val = Box.rat a.val k := by
  rw [rat,val_div]
  simp [val,Box.rat,Box.int]
theorem val_series (x : B) (n : ℕ) :
    (x.series n).1.val = (x.val.series n).1 ∧ (x.series n).2.val = (x.val.series n).2 := by
  induction n with
  | zero => simp [series,Box.series]
  | succ n ih => simp only [series,Box.series,val_div,val_mul,val_add,ih.1,ih.2,
      Int.natCast_add,Int.natCast_one,and_self]
theorem val_square (x : B) (n : ℕ) : (x.square n).val = x.val.square n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [square,Box.square,val_mul,ih]
@[simp] theorem val_evalExp (x : B) : x.evalExp.val = x.val.evalExp := by
  simp only [evalExp,Box.evalExp,val_square,val_grow,(val_series _ _).2,val_div,
    Int.natCast_pow,Int.natCast_one,Nat.cast_ofNat]

end B
end TrackPower
