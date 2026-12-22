module
public import TrackQuadrature.Cycle
import all TrackQuadrature.Cycle
@[expose] public section


/-! Exact lowering of the 56-term exponential, including the early return
at 384, directed rounding in each term, and the final squarings. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


namespace B

private abbrev ExpPair := MProd I I
private def powerTerm (q : I) (i : ℕ) (s : ExpPair) : ExpPair :=
  let p := overNat (mul s.2 q) i
  ⟨add s.1 p,p⟩
private def expTerms (u : I) : ExpPair :=
  forIn (m:=Id) [1:57] (⟨one,one⟩ : ExpPair) (fun i s => .yield (powerTerm u i s))

private def smallBox (q : I) := recipPos (add (expTerms q).1 ⟨0,1⟩)

def expStep (q : B) (i : ℕ) (s : B × B) : B × B :=
  let p := s.2.timesOver q (1+i)
  (s.1.plus p,p)
def expSum (q : B) : B := (cycles (expStep q) (o,o) 56).1
def expSmall (q : B) : B := ((expSum q).plus ⟨0,1⟩).inv

private theorem end_small {q : B} {x : I} (h : R q x) (hp : 0 < q.l) :
    R ((q.plus ⟨0,1⟩).inv) (recipPos (add x ⟨0,1⟩)) := by
  have tail : R ⟨0,1⟩ ⟨0,1⟩ := ⟨by decide,rfl,rfl⟩
  exact (h.plus tail).inv hp

private theorem small_ok {a : B} {u : I} (hu : R a u) : R (expSmall a) (smallBox u) := by
  let rel (s : B × B) (v : ExpPair) := R s.1 v.1 ∧ R s.2 v.2 ∧ 0 < s.1.l
  have hh : rel (o,o) ⟨one,one⟩ := ⟨R.o,R.o,Upos⟩
  have h : rel (cycles (expStep a) (o,o) 56) (expTerms u) := by
    unfold expTerms
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact cycles_ok rel (expStep a) (powerTerm u) 1 56 hh
      (by
        intro i s v h
        have hp := h.2.1.timesOver hu (show 0<1+i by omega)
        exact ⟨h.1.plus hp,hp,Nat.add_pos_left h.2.2 _⟩)
  have hi : R (expSum a) (expTerms u).1 := h.1
  have hp : 0 < (expSum a).l := h.2.2
  exact end_small hi hp

private abbrev S := MProd ℕ I
private def halve (_ : ℕ) (s : S) : ForInStep S :=
  if s.2.hi ≤ unit/32 then .done s else .yield ⟨s.1+1,overNat s.2 2⟩
private def cut (x : I) : I := ⟨x.lo,min x.hi ((bits:ℤ)*unit)⟩
private def shrink (x : I) := forIn (m:=Id) [:20] (⟨0,cut x⟩ : S) halve
private def squares (n : ℕ) (x : I) :=
  forIn (m:=Id) [:n] x fun _ s => .yield (mul s s)

def halveN (x : B) (k : ℕ) : ℕ → ℕ × B
  | 0 => (k,x)
  | t+1 => if Nat.ble x.h (U/32) then (k,x) else halveN (x.over 2) (k+1) t
termination_by structural t => t

def clipped (x : B) : B := ⟨x.l,min x.h (bits*U)⟩
def reducedExp (x : B) := halveN x.clipped 0 20
def sqrs (x : B) (n : ℕ) := cycles (fun _ s => s.times s) x n
def expCore (x : B) : B :=
  let d := reducedExp x
  (expSmall d.2).sqrs d.1
def exp (x : B) : B :=
  if Nat.ble (bits*U) x.l then ⟨0,1⟩ else
  let s := expCore x
  if Nat.ble x.h (bits*U) then s else ⟨0,s.h⟩

private def MatchesExp (a : ℕ × B) (x : S) := a.1 = x.1 ∧ R a.2 x.2 ∧ x.2.hi ≤ unit/32

private theorem halve_ok {a : B} {x : I} (hx : R a x) (k : ℕ) (ks : List ℕ)
    (bound : a.h ≤ (U/32)*2^ks.length) :
    MatchesExp (halveN a k ks.length) (forIn (m:=Id) ks (⟨k,x⟩ : S) halve) := by
  have eq : (Nat.ble a.h (U/32) = true) ↔ x.hi ≤ unit/32 := by
    rw [Nat.ble_eq,←hx.hi,←castU]
    omega
  induction ks generalizing k a x with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at bound
    exact ⟨rfl,hx,eq.mp (Nat.ble_eq.mpr bound)⟩
  | cons i ks ih =>
    rw [List.forIn_cons,List.length_cons,halveN]
    by_cases small : x.hi ≤ unit/32
    · simp only [halve,if_pos small,if_pos (eq.mpr small)]
      exact ⟨rfl,hx,small⟩
    · simp only [halve,if_neg small,if_neg (mt eq.mp small)]
      have hy := hx.over (by decide : 0<2)
      have bound' : (a.over 2).h ≤ (U/32)*2^ks.length := by
        rw [List.length_cons,pow_succ,←Nat.mul_assoc] at bound
        exact (ceil_le_iff (by decide : 0<2)).mpr bound
      apply ih hy _ bound'
      rw [Nat.ble_eq,←hy.hi,←castU]
      omega

private theorem shrink_ok {a : B} {x : I} (hx : R a x) (h : a.l < bits*U) :
    MatchesExp (reducedExp a) (shrink x) := by
  have hc : R (clipped a) (cut x) := by
    have hl : x.lo < (bits:ℤ)*unit := by
      rw [←hx.lo,←castU]
      exact_mod_cast h
    exact ⟨by simp [ok,cut,valid hx.good,hl.le],hx.lo,by simp [clipped,cut,hx.hi,castU]⟩
  have hh : (clipped a).h ≤ (U/32)*2^20 :=
    (min_le_right _ (bits*U)).trans (by decide)
  unfold shrink
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa only [reducedExp,List.length_range'] using!
    halve_ok hc 0 (List.range' 0 20) (by rwa [List.length_range'])

private theorem sqrs_ok {a : B} {x : I} (hx : R a x) (n : ℕ) :
    R (a.sqrs n) (squares n x) := by
  unfold sqrs squares
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using cycles_ok R (fun _ s => s.times s) (fun _ s => mul s s)
    0 n hx (fun _ _ _ h => h.times h)

private def finish (x : I) (s : S) : I :=
  if s.2.hi > unit/32 then invalid else
  let y := squares s.1 (smallBox s.2)
  if !ok y then invalid else if (bits:ℤ)*unit < x.hi then ⟨0,y.hi⟩ else y

private theorem exp_eq (x : I) (hx : Pos x) :
    expNeg (neg x) = if (bits:ℤ)*unit ≤ x.lo then ⟨0,1⟩ else finish x (shrink x) := by
  let y := neg x
  let init : I := ⟨-y.hi,min (-y.lo) ((bits:ℤ)*unit)⟩
  let s := forIn (m:=Id) [:20] (⟨0,init⟩ : S) halve
  let last := fun (t : S) =>
    if t.2.hi > unit/32 then invalid else
    let z := squares t.1 (smallBox t.2)
    if !ok z then invalid else if y.lo < -((bits:ℤ)*unit) then ⟨0,z.hi⟩ else z
  have he : expNeg (neg x) =
      (if (!ok y || decide (y.hi>0))=true then invalid else
       if y.hi ≤ -((bits:ℤ)*unit) then ⟨0,1⟩ else last s) := by rfl
  have v : ok y = true := I.valid_of_contains (I.contains_neg (present hx.good))
  have p : ¬ y.hi > 0 := not_lt.mpr (neg_nonpos.mpr hx.nn)
  have ei : init = cut x := by simp [init,cut,y,neg]
  have es : s = shrink x := by unfold s; rw [ei]; rfl
  have ec : y.hi ≤ -((bits:ℤ)*unit) ↔ (bits:ℤ)*unit ≤ x.lo := neg_le_neg_iff
  have ed : y.lo < -((bits:ℤ)*unit) ↔ (bits:ℤ)*unit < x.hi := neg_lt_neg_iff
  rw [he]
  simp only [v,p,decide_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,ec,es,last,ed,finish]

theorem R.exp {a : B} {x : I} (hx : R a x) : R a.exp (expNeg (neg x)) := by
  rw [exp_eq x hx.pos,B.exp]
  have ec : (Nat.ble (bits*U) a.l = true) ↔ (bits:ℤ)*unit ≤ x.lo := by
    rw [Nat.ble_eq,←hx.lo,←castU]
    exact_mod_cast Iff.rfl
  by_cases tail : Nat.ble (bits*U) a.l = true
  · rw [if_pos tail,if_pos (ec.mp tail)]
    exact ⟨by decide,rfl,rfl⟩
  rw [if_neg tail,if_neg (mt ec.mpr tail)]
  have lt : a.l < bits*U := lt_of_not_ge (by rwa [←Nat.ble_eq])
  have hr := shrink_ok hx lt
  have hs : R (expCore a) (squares (shrink x).1 (smallBox (shrink x).2)) := by
    unfold expCore
    rw [←hr.1]
    exact sqrs_ok (small_ok hr.2.1) _
  simp only [finish,if_neg (not_lt.mpr hr.2.2),hs.good,Bool.not_true,Bool.false_eq_true,if_false]
  have eq : (Nat.ble a.h (bits*U) = true) ↔ x.hi ≤ (bits:ℤ)*unit := by
    rw [Nat.ble_eq,←hx.hi,←castU]
    exact_mod_cast Iff.rfl
  by_cases cut : Nat.ble a.h (bits*U) = true
  · rw [if_pos cut,if_neg (not_lt.mpr (eq.mp cut))]
    exact hs
  rw [if_neg cut,if_pos (lt_of_not_ge (mt eq.mpr cut))]
  exact ⟨by simp [ok,hs.pos.hi],rfl,hs.hi⟩

end B
end TrackQuadrature
