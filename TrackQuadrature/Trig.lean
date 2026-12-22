module
public import TrackQuadrature.Cycle
import all TrackQuadrature.Cycle
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


private abbrev V := MProd I I
private def term (q : I) (i : ℕ) (s : V) : V :=
  ⟨mul s.1 q,add s.2 (overNat s.1 (2*i+1))⟩
private def terms (u : I) : V :=
  forIn (m:=Id) [:96] (⟨u,zero⟩ : V) (fun i s => .yield (term (neg (mul u u)) i s))

def atanStep (q : A) (i : ℕ) (s : A × A) : A × A :=
  (s.1.times q,s.2.plus (s.1.over (2*i+1)))

def arctan (n : ℕ) :=
  let u := A.fromB (B.r 1 n)
  (cycles (atanStep (u.times u).turn) (u,A.z) 96).2.widen 1

theorem atan_ok (n : ℕ) (hn : 5 ≤ n) : A.R (arctan n) (atanInv n) := by
  let a := A.fromB (B.r 1 n)
  let u := rat 1 n
  let rel (s : A × A) (v : V) := A.R s.1 v.1 ∧ A.R s.2 v.2
  have ha : A.R a u := A.R.fromB (B.R.r _ _ (by omega))
  have hh : rel (a,A.z) ⟨u,zero⟩ := ⟨ha,A.R.z⟩
  have h := cycles_ok rel (atanStep (a.times a).turn) (term (neg (mul u u))) 0 96 hh
    (by
      intro i s v h
      rw [zero_add]
      exact ⟨h.1.times (ha.times ha).turn,h.2.plus (h.1.over (Nat.succ_pos _))⟩)
  have he : atanInv n = widenUnits (terms u).2 1 := by
    simp only [atanInv,if_neg (not_lt.mpr hn)]
    rfl
  rw [he]
  unfold terms
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact h.2.widen 1

def mach := ((arctan 5).stretch 16).minus ((arctan 239).stretch 4)
theorem mach_ok : A.R mach pi :=
  ((atan_ok 5 (by decide)).stretch 16).minus ((atan_ok 239 (by decide)).stretch 4)

structure C where
  re : A
  im : A
  deriving Inhabited, Repr, DecidableEq

namespace C

def times (x y : C) : C :=
  ⟨(x.re.times y.re).minus (x.im.times y.im),(x.re.times y.im).plus (x.im.times y.re)⟩
def one : C := ⟨A.o,A.z⟩

structure R (a : C) (x : PairI) : Prop where
  re : A.R a.re x.re
  im : A.R a.im x.im

theorem R.one : R C.one ⟨SPA.one,zero⟩ := ⟨A.R.o,A.R.z⟩
theorem R.times {a b : C} {x y : PairI} (hx : R a x) (hy : R b y) :
    R (a.times b) (SPA.times x y) :=
  ⟨(hx.re.times hy.re).minus (hx.im.times hy.im),
    (hx.re.times hy.im).plus (hx.im.times hy.re)⟩
end C

private abbrev CS := MProd I (MProd I (MProd I I))
private def cisStep (u : I) (i : ℕ) (s : CS) : CS :=
  let cv := overNat (mul s.2.1 u) ((2*i-1)*(2*i))
  let sv := overNat (mul s.2.2.2 u) ((2*i)*(2*i+1))
  ⟨add s.1 cv,cv,add s.2.2.1 sv,sv⟩
private def cisSums (x : I) : CS :=
  forIn (m:=Id) [1:51] (⟨one,one,x,x⟩ : CS) (fun i s => .yield (cisStep (neg (mul x x)) i s))

def trigStep (u : A) (j : ℕ) (s : A × A × A × A) :=
  let i := 1+j
  let cv := (s.2.1.times u).over ((2*i-1)*(2*i))
  let sv := (s.2.2.2.times u).over ((2*i)*(2*i+1))
  (s.1.plus cv,cv,s.2.2.1.plus sv,sv)

def trig (a : B) : C :=
  let v := A.fromB a
  let s := cycles (trigStep (v.times v).turn) (A.o,A.o,v,v) 50
  ⟨s.1.widen 1,s.2.2.1.widen 1⟩

theorem trig_ok {a : B} {x : I} (hx : B.R a x) (cap : a.h ≤ U) :
    C.R (trig a) (cisUnit x) := by
  have he : cisUnit x = (if (!ok x || decide ((absI x).hi>unit))=true then ⟨invalid,invalid⟩
     else ⟨widenUnits (cisSums x).1 1,widenUnits (cisSums x).2.2.1 1⟩) := rfl
  have abs : absI x = x := by simp [absI,hx.good,hx.pos.nn]
  have hi : x.hi ≤ unit := by rw [←hx.hi,←castU]; omega
  have good : ¬ ((!ok x || decide ((absI x).hi > unit)) = true) := by
    simp [abs,hx.good,not_lt.mpr hi]
  let rel (s : A × A × A × A) (v : CS) := A.R s.1 v.1 ∧ A.R s.2.1 v.2.1 ∧
    A.R s.2.2.1 v.2.2.1 ∧ A.R s.2.2.2 v.2.2.2
  let v := A.fromB a
  have ha : A.R v x := A.R.fromB hx
  have init : rel (A.o,A.o,v,v) ⟨one,one,x,x⟩ := ⟨A.R.o,A.R.o,ha,ha⟩
  have h := cycles_ok rel (trigStep (v.times v).turn) (cisStep (neg (mul x x))) 1 50 init
    (by
      intro i s w d
      have u := (ha.times ha).turn
      have c := (d.2.1.times u).over (show 0<(2*(1+i)-1)*(2*(1+i)) by
        exact Nat.mul_pos (by omega) (by omega))
      have t := (d.2.2.2.times u).over (show 0<(2*(1+i))*(2*(1+i)+1) by positivity)
      exact ⟨d.1.plus c,c,d.2.2.1.plus t,t⟩)
  rw [he,if_neg good]
  unfold cisSums
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ⟨h.1.widen 1,h.2.2.1.widen 1⟩

end TrackQuadrature
