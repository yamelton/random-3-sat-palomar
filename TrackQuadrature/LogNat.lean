module
public import TrackQuadrature.Cycle
import all TrackQuadrature.Cycle
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


namespace B

private abbrev V := MProd I I
private def term (q : I) (i : ℕ) (s : V) : V :=
  ⟨mul s.1 q,add s.2 (overNat s.1 (2*i+1))⟩
private def terms (u : I) : V :=
  forIn (m:=Id) [:200] (⟨u,zero⟩ : V) (fun i s => .yield (term (mul u u) i s))

def oddStep (q : B) (i : ℕ) (s : B × B) : B × B :=
  (s.1.times q,s.2.plus (s.1.over (2*i+1)))
def odds (u : B) : B :=
  (cycles (oddStep (u.times u)) (u,z) 200).2

private theorem odds_ok {a : B} {u : I} (hu : R a u) : R (odds a) (terms u).2 := by
  let rel (s : B × B) (v : V) := R s.1 v.1 ∧ R s.2 v.2
  have hh : rel (a,z) ⟨u,zero⟩ := ⟨hu,R.z⟩
  have h := cycles_ok rel (oddStep (a.times a)) (term (mul u u)) 0 200 hh
    (by
      intro i s v h
      rw [zero_add]
      exact ⟨h.1.times (hu.times hu),h.2.plus (h.1.over (Nat.succ_pos _))⟩)
  unfold odds terms
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact h.2

def arg (x : B) := (x.minus o).quo (x.plus o)
def logStep (x : B) := (A.fromB ((odds x.arg).stretch 2)).widen 1
def logOK (x : B) := Nat.ble U x.l && Nat.ble x.arg.h (U/2)

theorem R.logStep {a : B} {x : I} (hx : R a x) (h : logOK a = true) :
    A.R a.logStep (logUnit x) := by
  simp only [logOK,Bool.and_eq_true,Nat.ble_eq] at h
  let u := divPos (sub x one) (add x one)
  have pd : 0 < (a.plus B.o).l := Nat.add_pos_right a.l Upos
  have pu : R a.arg u := (hx.minus R.o h.1).quo (hx.plus R.o) pd
  have abs : absI u = u := by simp [absI,pu.good,pu.pos.nn]
  have bound : u.hi ≤ unit/2 := by
    rw [←pu.hi,←castU]
    exact_mod_cast h.2
  have good : ¬ ((!ok u || decide ((absI u).hi > unit/2)) = true) := by
    simp [abs,pu.good,not_lt.mpr bound]
  have he : logUnit x = widenUnits (scale (terms u).2 2) 1 := by
    simp only [logUnit,show divPos (sub x one) (add x one)=u by rfl,if_neg good]
    rfl
  rw [he]
  exact (A.R.fromB ((odds_ok pu).stretch 2)).widen 1

def twoLog := logStep (w 2)
theorem twoLog_ok : A.R twoLog ln2 := (R.w 2).logStep (by decide +kernel)

private abbrev Shift := MProd ℕ I
private def twice (_ : ℕ) (s : Shift) : ForInStep Shift :=
  if s.2.lo ≥ unit then .done s else .yield ⟨s.1+1,scale s.2 2⟩
private def shifted (x : I) := forIn (m:=Id) [:bits+1] (⟨0,x⟩ : Shift) twice

def norm (x : B) (k : ℕ) : ℕ → ℕ × B
  | 0 => (k,x)
  | t+1 => if Nat.ble U x.l then (k,x) else norm (x.stretch 2) (k+1) t
termination_by structural t => t

def reduced (x : B) := norm x 0 (bits+1)

private def Matches (a : ℕ × B) (x : Shift) := a.1 = x.1 ∧ R a.2 x.2

private theorem norm_ok {a : B} {x : I} (hx : R a x) (k : ℕ) (ks : List ℕ) :
    Matches (norm a k ks.length) (forIn (m:=Id) ks (⟨k,x⟩ : Shift) twice) := by
  induction ks generalizing k a x with
  | nil => exact ⟨rfl,hx⟩
  | cons i ks ih =>
    rw [List.forIn_cons,List.length_cons,norm]
    have eq : (Nat.ble U a.l = true) ↔ x.lo ≥ unit := by
      rw [Nat.ble_eq,←hx.lo,←castU]
      omega
    by_cases large : x.lo ≥ unit
    · simp only [twice,if_pos large,if_pos (eq.mpr large)]
      exact ⟨rfl,hx⟩
    · simp only [twice,if_neg large,if_neg (mt eq.mp large)]
      exact ih (hx.stretch 2) _

def logNegWith (two : A) (a : B) :=
  let v := a.reduced
  (v.2.logStep.minus (two.stretch v.1)).turn

def logNegOK (a : B) := Nat.ble 1 a.l && Nat.ble a.h U && a.reduced.2.logOK

theorem R.logNeg {a : B} {x : I} (hx : R a x) {two : A} (ht : A.R two ln2)
    (h : logNegOK a = true) : A.R (logNegWith two a) (neg (logBelowOne x)) := by
  simp only [logNegOK,Bool.and_eq_true,Nat.ble_eq] at h
  have lo : 0 < x.lo := by rw [←hx.lo]; omega
  have hi : x.hi ≤ unit := by rw [←hx.hi,←castU]; omega
  let bad := (!ok x || decide (x.lo≤0) || decide (x.hi>unit))
  have he : logBelowOne x = if bad then invalid else
      sub (logUnit (shifted x).2) (scale ln2 (shifted x).1) := rfl
  have hn : ¬bad = true := by simp [bad,hx.good,not_le.mpr lo,not_lt.mpr hi]
  have hr : Matches a.reduced (shifted x) := by
    unfold reduced shifted
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa [Std.Legacy.Range.size] using norm_ok hx 0 (List.range' 0 (bits+1))
  rw [he,if_neg hn,←hr.1]
  exact ((hr.2.logStep h.2).minus (ht.stretch _)).turn

end B
end TrackQuadrature
