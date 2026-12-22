module
public import TrackPower.Ball
import all TrackPower.Ball
@[expose] public section


/-! Complex powers for the two tables in a transform sample.
The Taylor accumulation, order of products, and directed rounding
are the same as in the original complex box operations. -/
namespace TrackPower
open ThreeSat.Enclosure

structure C where
  re : B
  im : B

namespace C

def val (z : C) := CBox.mk z.re.val z.im.val
def one := C.mk B.one B.zero
def zero := C.mk B.zero B.zero
def add (z w : C) := C.mk (z.re.add w.re) (z.im.add w.im)
def mul (z w : C) :=
  C.mk ((z.re.mul w.re).sub (z.im.mul w.im))
    ((z.im.mul w.re).add (z.re.mul w.im))
def div (z : C) (k : ℕ) := C.mk (z.re.div k) (z.im.div k)
def grow (z : C) (k : ℕ) := C.mk (z.re.grow k) (z.im.grow k)

def series (z : C) : ℕ → C × C
  | 0 => (one,zero)
  | j+1 =>
    let t := series z j
    ((t.1.mul z).div (j+1),t.2.add t.1)
def square (z : C) : ℕ → C
  | 0 => z
  | j+1 =>
    let t := square z j
    t.mul t

def evalExp (z : C) :=
  let v := z.div (2^26)
  square ((series v 20).2.grow 1) 26

def ladder (x : C) (m : ℕ) : ℕ → C
  | 0 => one
  | j+1 =>
    if m = 0 then one else
    let a := ladder x (m/2) j
    let u := a.mul a
    if m%2=0 then u else u.mul x

def pow (x : C) (m : ℕ) := x.ladder m 9

@[simp] theorem val_one : one.val = 1 := by simp only [one,val,B.val_one,B.val_zero];rfl
@[simp] theorem val_zero : zero.val = 0 := by simp only [zero,val,B.val_zero];rfl
@[simp] theorem val_add (z w : C) : (z.add w).val = z.val+w.val := by
  simp only [add,val,B.val_add];rfl
@[simp] theorem val_mul (z w : C) : (z.mul w).val = z.val*w.val := by
  simp only [mul,val,B.val_mul,B.val_add,B.val_sub];rfl
@[simp] theorem val_div (z : C) (k : ℕ) : (z.div k).val = z.val.div k := by
  simp [val,div,CBox.div]
@[simp] theorem val_grow (z : C) (k : ℕ) : (z.grow k).val = z.val.grow k := by
  simp [val,grow,CBox.grow]

theorem val_series (x : C) (n : ℕ) :
    (x.series n).1.val = (x.val.series n).1 ∧ (x.series n).2.val = (x.val.series n).2 := by
  induction n with
  | zero => simp [series,CBox.series]
  | succ n ih => simp only [series,CBox.series,val_div,val_mul,val_add,ih.1,ih.2,
      Int.natCast_add,Int.natCast_one,and_self]

theorem val_square (x : C) (n : ℕ) : (x.square n).val = x.val.square n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [square,CBox.square,val_mul,ih]

@[simp] theorem val_evalExp (x : C) : x.evalExp.val = x.val.evalExp := by
  simp only [evalExp,CBox.evalExp,val_square,val_grow,(val_series _ _).2,val_div,
    Int.natCast_pow,Int.natCast_one,Nat.cast_ofNat]

theorem val_ladder (x : C) (m j : ℕ) (h : m < 2^j) :
    (x.ladder m j).val = x.val.pow m := by
  induction j generalizing m with
  | zero =>
    have : m = 0 := by simp at h;omega
    subst m
    rw [CBox.pow.eq_1]
    simp [ladder]
  | succ j ih =>
    rw [CBox.pow.eq_1,ladder]
    by_cases hz : m = 0
    · simp [hz]
    have hk : m/2 < 2^j := by rw [pow_succ] at h;omega
    by_cases he : m%2=0 <;> simp [hz,he,ih _ hk]

theorem val_pow (x : C) (m : ℕ) (h : m < 512) :
    (x.pow m).val = x.val.pow m := val_ladder _ _ 9 h

end C
end TrackPower

