module
public import TrackQuadrature.NatBox
import all TrackQuadrature.NatBox
@[expose] public section


/-! A difference of naturals encodes signed intermediate sums. Splitting
by sign happens immediately before a multiplication or division. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


structure D where
  p : ℕ
  n : ℕ
  deriving Inhabited, Repr, DecidableEq

namespace D

def val (x : D) : ℤ := x.p - (x.n:ℤ)
def pos (x : D) := x.p - x.n
def neg (x : D) := x.n - x.p

def ofNat (x : ℕ) : D := ⟨x,0⟩
def turn (x : D) : D := ⟨x.n,x.p⟩
def plus (x y : D) : D := ⟨x.p+y.p,x.n+y.n⟩
def minus (x y : D) : D := x.plus y.turn
def times (x y : D) : D := ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩
def stretch (x : D) (n : ℕ) : D := ⟨x.p*n,x.n*n⟩
def lower (x : D) (d : ℕ) : D := ⟨x.pos/d,ceil x.neg d⟩
def upper (x : D) (d : ℕ) : D := ⟨ceil x.pos d,x.neg/d⟩
def below (x y : D) := Nat.ble (1+x.p+y.n) (y.p+x.n)
def le (x y : D) := Nat.ble (x.p+y.n) (y.p+x.n)

@[simp] theorem ofNat_val (n : ℕ) : (ofNat n).val = (n:ℤ) := by simp [ofNat,val]
@[simp] theorem turn_val (x : D) : x.turn.val = -x.val := by simp [turn,val]
@[simp] theorem plus_val (x y : D) : (x.plus y).val = x.val+y.val := by
  simp only [plus,val,Int.natCast_add]; ring
@[simp] theorem minus_val (x y : D) : (x.minus y).val = x.val-y.val := by
  simp [minus,sub_eq_add_neg]
@[simp] theorem times_val (x y : D) : (x.times y).val = x.val*y.val := by
  simp only [times,val,Int.natCast_add,Int.natCast_mul]; ring
@[simp] theorem stretch_val (x : D) (n : ℕ) : (x.stretch n).val = x.val*n := by
  simp [stretch,val,sub_mul]

theorem pos_val (x : D) : (x.pos:ℤ) = max x.val 0 := by
  unfold pos val
  omega
theorem neg_val (x : D) : (x.neg:ℤ) = max (-x.val) 0 := by
  unfold neg val
  omega
theorem p_of_nn {x : D} (h : 0 ≤ x.val) : (x.pos:ℤ) = x.val := by
  rw [pos_val,max_eq_left h]
theorem n_of_nn {x : D} (h : 0 ≤ x.val) : (x.neg:ℤ) = 0 := by
  rw [neg_val,max_eq_right (by omega)]
theorem p_of_np {x : D} (h : x.val ≤ 0) : (x.pos:ℤ) = 0 := by
  rw [pos_val,max_eq_right h]
theorem n_of_np {x : D} (h : x.val ≤ 0) : (x.neg:ℤ) = -x.val := by
  rw [neg_val,max_eq_left (by omega)]

@[simp] theorem lower_val (x : D) (d : ℕ) : (x.lower d).val = x.val/d := by
  change (↑(x.pos/d):ℤ) - ↑(ceil x.neg d) = _
  rw [Int.natCast_ediv,ceil_cast,ceilDiv]
  rcases le_total 0 x.val with h|h
  · rw [p_of_nn h,n_of_nn h]; simp
  · rw [p_of_np h,n_of_np h]; simp
@[simp] theorem upper_val (x : D) (d : ℕ) : (x.upper d).val = ceilDiv x.val d := by
  have he : x.upper d = (x.turn.lower d).turn := rfl
  rw [he,turn_val,lower_val,turn_val,ceilDiv]
theorem below_iff (x y : D) : x.below y = true ↔ x.val < y.val := by
  rw [below,Nat.ble_eq,val,val]
  omega
theorem le_iff (x y : D) : x.le y = true ↔ x.val ≤ y.val := by
  rw [le,Nat.ble_eq,val,val]
  omega

end D

structure A where
  l : D
  h : D
  deriving Inhabited, Repr, DecidableEq

namespace A

def val (a : A) : I := ⟨a.l.val,a.h.val⟩
def fromB (x : B) : A := ⟨.ofNat x.l,.ofNat x.h⟩
def z : A := fromB B.z
def o : A := fromB B.o
def turn (x : A) : A := ⟨x.h.turn,x.l.turn⟩
def plus (x y : A) : A := ⟨x.l.plus y.l,x.h.plus y.h⟩
def minus (x y : A) : A := ⟨x.l.minus y.h,x.h.minus y.l⟩
def stretch (x : A) (n : ℕ) : A := ⟨x.l.stretch n,x.h.stretch n⟩
def «over» (x : A) (n : ℕ) : A := ⟨x.l.lower n,x.h.upper n⟩
def widen (x : A) (n : ℕ) : A := ⟨x.l.minus (.ofNat n),x.h.plus (.ofNat n)⟩
def asB (x : A) : B := ⟨x.l.pos,x.h.pos⟩
def isPos (x : A) : Bool := Nat.ble x.l.n x.l.p

structure R (a : A) (x : I) : Prop where
  good : ok x = true
  lo : a.l.val = x.lo
  hi : a.h.val = x.hi

namespace R
variable {a b : A} {x y : I}

theorem eq (hx : R a x) : a.val = x := by
  cases x
  simp [val,hx.lo,hx.hi]
theorem ordered (hx : R a x) : a.l.val ≤ a.h.val := by
  rw [hx.lo,hx.hi]
  exact valid hx.good
theorem fromB {q : B} (h : B.R q x) : R (A.fromB q) x :=
  ⟨h.good,by simp [A.fromB,h.lo],by simp [A.fromB,h.hi]⟩
theorem z : R A.z zero := fromB B.R.z
theorem o : R A.o one := fromB B.R.o
theorem turn (hx : R a x) : R a.turn (neg x) :=
  ⟨I.valid_of_contains (I.contains_neg (present hx.good)),by simp [A.turn,neg,hx.hi],
    by simp [A.turn,neg,hx.lo]⟩

theorem plus (hx : R a x) (hy : R b y) : R (a.plus b) (add x y) := by
  refine ⟨validAdd hx.good hy.good,?_,?_⟩ <;>
    simp [A.plus,add,hx.good,hy.good,hx.lo,hx.hi,hy.lo,hy.hi]
theorem minus (hx : R a x) (hy : R b y) : R (a.minus b) (sub x y) :=
  hx.plus hy.turn
theorem stretch (hx : R a x) (n : ℕ) : R (a.stretch n) (scale x n) := by
  refine ⟨validScale hx.good n,?_,?_⟩ <;> simp [A.stretch,scale,hx.good,hx.lo,hx.hi]
theorem «over» (hx : R a x) {n : ℕ} (hn : 0<n) : R (a.over n) (overNat x n) := by
  refine ⟨I.valid_of_contains (I.contains_overNat (present hx.good) hn),?_,?_⟩ <;>
    simp [A.over,overNat,hx.good,hn,hx.lo,hx.hi]

theorem widen (hx : R a x) (n : ℕ) : R (a.widen n) (widenUnits x n) := by
  refine ⟨?_,?_,?_⟩
  · have h := valid hx.good
    simp only [widenUnits,if_true,ok,decide_eq_true_eq,h]
    omega
  · simp [A.widen,widenUnits,hx.good,hx.lo]
  · simp [A.widen,widenUnits,hx.good,hx.hi]

theorem asB (hx : R a x) (h : a.isPos = true) : B.R a.asB x := by
  rw [A.isPos,Nat.ble_eq] at h
  have hp : 0 ≤ a.l.val := by unfold D.val; omega
  exact ⟨hx.good,(D.p_of_nn hp).trans hx.lo,(D.p_of_nn (hp.trans hx.ordered)).trans hx.hi⟩

theorem lt (hx : R a x) (hy : R b y) (h : a.h.below b.l = true) :
    below x y = true := by
  have w := (D.below_iff _ _).mp h
  rw [hx.hi,hy.lo] at w
  simp [below,hx.good,hy.good,w]
theorem le (hx : R a x) (hy : R b y) (h : a.h.le b.l = true) :
    atMost x y = true := by
  have w := (D.le_iff _ _).mp h
  rw [hx.hi,hy.lo] at w
  simp [atMost,hx.good,hy.good,w]

end R
end A
end TrackQuadrature
