module
public import TrackQuadrature.Basic
import all TrackQuadrature.Basic
@[expose] public section


/-! Exact dyadic arithmetic on the kernel's primitive natural numbers.
Each R certificate also proves that the original interval is valid. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


def U : ℕ := 2^384
theorem castU : (U:ℤ) = unit := by decide
theorem Upos : 0 < U := by decide

def ceil (a d : ℕ) := (a+(d-1))/d

theorem ceil_cast (a d : ℕ) : (ceil a d : ℤ) = ceilDiv a d := by
  by_cases hd : d = 0
  · simp [hd,ceil,ceilDiv]
  have h := Nat.pos_of_ne_zero hd
  cases a with
  | zero =>
    simp [ceil,ceilDiv,Nat.div_eq_of_lt (by omega : d-1 < d)]
  | succ a =>
    unfold ceil ceilDiv
    rw [show -(↑(a+1) : ℤ) = Int.negSucc a by rw [Int.negSucc_eq]; simp]
    rw [Int.negSucc_ediv a (by omega),neg_neg]
    rw [show a+1+(d-1) = a+d by omega,Nat.add_div_right a h]
    simp
    rfl

theorem ceil_le_iff {a d k : ℕ} (hd : 0 < d) : ceil a d ≤ k ↔ a ≤ k*d := by
  rw [ceil,Nat.div_le_iff_le_mul hd]
  omega

theorem ceil_ceil (a d k : ℕ) : ceil (ceil a d) k = ceil a (d*k) := by
  by_cases hd : d=0
  · subst d
    by_cases hk : k=0
    · simp [hk,ceil]
    simp [ceil,Nat.div_eq_of_lt (by omega : k-1 < k)]
  by_cases hk : k=0
  · simp [hk,ceil]
  have pd := Nat.pos_of_ne_zero hd
  have pk := Nat.pos_of_ne_zero hk
  apply eq_of_forall_ge_iff
  intro b
  rw [ceil_le_iff pk,ceil_le_iff pd,ceil_le_iff (Nat.mul_pos pd pk),Nat.mul_assoc,Nat.mul_comm k d]

structure B where
  l : ℕ
  h : ℕ
  deriving Inhabited, Repr, DecidableEq

namespace B

def val (a : B) : I := ⟨a.l,a.h⟩
def z : B := ⟨0,0⟩
def o : B := ⟨U,U⟩
def r (a d : ℕ) : B := ⟨a*U/d,ceil (a*U) d⟩
def w (a : ℕ) : B := ⟨a*U,a*U⟩
def plus (a b : B) : B := ⟨a.l+b.l,a.h+b.h⟩
def minus (a b : B) : B := ⟨a.l-b.h,a.h-b.l⟩
def times (a b : B) : B := ⟨a.l*b.l/U,ceil (a.h*b.h) U⟩
def timesOver (a b : B) (d : ℕ) : B := ⟨a.l*b.l/(U*d),ceil (a.h*b.h) (U*d)⟩
def stretch (a : B) (n : ℕ) : B := ⟨a.l*n,a.h*n⟩
def «over» (a : B) (d : ℕ) : B := ⟨a.l/d,ceil a.h d⟩
def inv (a : B) : B := ⟨U^2/a.h,ceil (U^2) a.l⟩
def quo (a b : B) : B := a.times b.inv

structure R (a : B) (x : I) : Prop where
  good : ok x = true
  lo : (a.l:ℤ) = x.lo
  hi : (a.h:ℤ) = x.hi

namespace R
variable {a b : B} {x y : I}

theorem eq (hx : R a x) : a.val = x := by
  cases x
  simp [val,hx.lo,hx.hi]

theorem pos (hx : R a x) : Pos x := ⟨hx.good,by rw [←hx.lo]; omega⟩
theorem ordered (hx : R a x) : a.l ≤ a.h := by
  have h := valid hx.good
  rw [←hx.lo,←hx.hi] at h
  exact_mod_cast h

theorem z : R B.z zero := ⟨by decide,by decide,by decide⟩
theorem o : R B.o one := ⟨by decide,by decide,by decide⟩
theorem w (n : ℕ) : R (B.w n) (whole n) := by
  exact ⟨I.valid_of_contains (I.contains_whole _),by simp [B.w,whole,castU],
    by simp [B.w,whole,castU]⟩
theorem r (n d : ℕ) (pd : 0<d) : R (B.r n d) (rat n d) := by
  have hd : (0:ℤ)<d := by omega
  refine ⟨I.valid_of_contains (I.contains_rat _ _ hd),?_,?_⟩ <;>
    simp [B.r,rat,pd,castU,ceil_cast]

theorem plus (hx : R a x) (hy : R b y) : R (a.plus b) (add x y) := by
  refine ⟨validAdd hx.good hy.good,?_,?_⟩ <;>
    simp [B.plus,add,hx.good,hy.good,hx.lo,hx.hi,hy.lo,hy.hi]

theorem minus (hx : R a x) (hy : R b y) (h : b.h ≤ a.l) : R (a.minus b) (sub x y) := by
  have h' := hy.ordered.trans (h.trans hx.ordered)
  have vn := I.valid_of_contains (I.contains_neg (present hy.good))
  refine ⟨validSub hx.good hy.good,?_,?_⟩
  all_goals
    simp only [B.minus,sub,add,hx.good,vn,Bool.and_self,if_true]
    simp only [neg,Int.natCast_sub h,Int.natCast_sub h',hx.lo,hx.hi,hy.lo,hy.hi,sub_eq_add_neg]

theorem times (hx : R a x) (hy : R b y) : R (a.times b) (mul x y) := by
  refine ⟨validMul hx.good hy.good,?_,?_⟩ <;>
    simp only [B.times,hx.pos.mul_eq hy.pos,ceil_cast,Int.natCast_ediv,Int.natCast_mul,
      castU,hx.lo,hx.hi,hy.lo,hy.hi]

theorem stretch (hx : R a x) (n : ℕ) : R (a.stretch n) (scale x n) := by
  refine ⟨validScale hx.good n,?_,?_⟩ <;>
    simp [B.stretch,scale,hx.good,hx.lo,hx.hi]

theorem «over» (hx : R a x) {d : ℕ} (pd : 0<d) : R (a.over d) (overNat x d) := by
  refine ⟨(hx.pos.over pd).1.good,?_,?_⟩ <;>
    simp [B.over,overNat,hx.good,pd,ceil_cast,hx.lo,hx.hi]

theorem timesOver (hx : R a x) (hy : R b y) {d : ℕ} (hd : 0<d) :
    R (a.timesOver b d) (overNat (mul x y) d) := by
  have he : a.timesOver b d = (a.times b).over d := by
    simp [B.timesOver,B.times,B.over,Nat.div_div_eq_div_mul,ceil_ceil]
  rw [he]
  exact (hx.times hy).over hd

theorem inv (hx : R a x) (h : 0<a.l) : R a.inv (recipPos x) := by
  have hp : 0<x.lo := by rw [←hx.lo]; omega
  refine ⟨(Pos.inv hx.good hp).good,?_,?_⟩ <;>
    simp [B.inv,recipPos,hx.good,hp,castU,ceil_cast,hx.lo,hx.hi]

theorem quo (hx : R a x) (hy : R b y) (h : 0<b.l) : R (a.quo b) (divPos x y) :=
  hx.times (hy.inv h)

end R

end B
end TrackQuadrature
