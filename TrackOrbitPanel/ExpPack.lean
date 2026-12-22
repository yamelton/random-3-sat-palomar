module
public import TrackOrbitPanel.Exp
import all TrackOrbitPanel.Exp
public import TrackOrbitPanel.Digital
import all TrackOrbitPanel.Digital
@[expose] public section


/-! A finite checker for the packed 5 by 256 digit table. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_succ tab_zero tab_get)

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def Z.sameNat (x : Z) (v : ℕ) := Nat.beq x.p (Nat.add x.n v)
@[simp] theorem Z.sameNat_eq (x : Z) (v : ℕ) : x.sameNat v=true ↔ (v:ℤ)=x.val := by
  rw [Z.sameNat,Nat.beq_eq]
  change x.p=x.n+v ↔ _
  unfold Z.val
  omega

namespace Digits

def factor (t : ℕ) := Exponential.fast (R.ofI (rat (-1) (256^t)))
def value (t n : ℕ) := iter n R.one fun _ v => v.mul (factor t)
def encodedRow (t : ℕ) := tab (fun j => (value t j).grid.asG) 256

private abbrev D := MProd (Array Grid) I
private def append (t _i : ℕ) (s : D) : Id (ForInStep D) :=
  .yield ⟨s.1.push (toGrid s.2),mul s.2 (expNeg (rat (-1) (256^t)))⟩
private def extend (t : ℕ) (s : Array (Array Grid)) : Id (ForInStep (Array (Array Grid))) :=
  .yield (s.push (forIn (m:=Id) [:256] (⟨#[],one⟩ : D) (append t)).1)

private theorem row_eq (t : ℕ) :
    forIn (m:=Id) [:256] (⟨#[],one⟩ : D) (append t) =
       (⟨encodedRow t,(value t 256).asI⟩ : D) := by
  let a := fun n => (⟨tab (fun j => (value t j).grid.asG) n,(value t n).asI⟩ : D)
  have st : a 0=⟨#[],one⟩ := by simp [a,value,iter_zero]
  have next (i : ℕ) (_hi : i<256) : append t i (a i) = .yield (a (i+1)) := by
    have e : value t (i+1) = (value t i).mul (factor t) := iter_succ _ _ _
    simp only [append,a,tab_succ,e,R.grid_eq,R.mul_eq,factor,Exponential.fast_eq,R.ofI_eq]
  rw [←st,advanceZero (append t) a 256 next]
  rfl

theorem table_eq : expTables = tab encodedRow 5 := by
  have rep : expTables = forIn (m:=Id) [:5] #[] extend := rfl
  rw [rep,← tab_zero encodedRow]
  exact advanceZero extend (tab encodedRow) 5 fun i _ => by
    simp only [extend,row_eq,tab_succ]

def atStep (e : Digits) (t j : ℕ) (v : R) :=
  v.grid.l.sameNat (lane 64 (e.lo t) j) && v.grid.h.sameNat (lane 64 (e.hi t) j)

def trace (e : Digits) (t n : ℕ) :=
  iter n (R.one,true) fun j s => (s.1.mul (factor t),s.2 && e.atStep t j s.1)

def check (e : Digits) := all 5 fun t => (e.trace t 256).2

private theorem traced (e : Digits) (t n : ℕ) :
    (e.trace t n).1 = value t n ∧
    ((e.trace t n).2=true → ∀ j<n,e.atStep t j (value t j)=true) := by
  induction n with
  | zero => exact ⟨rfl,by simp⟩
  | succ n ih =>
    have step : e.trace t (n+1)=((e.trace t n).1.mul (factor t),
        (e.trace t n).2 && e.atStep t n (e.trace t n).1) := iter_succ _ _ _
    have ev : value t (n+1)=(value t n).mul (factor t) := iter_succ _ _ _
    rw [step,ev,ih.1]
    refine ⟨rfl,?_⟩
    intro h j hj
    obtain ⟨q,w⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · exact ih.2 q j lt
    · exact w

theorem checked {e : Digits} (h : e.check=true) : e.Exact := by
  intro t ht j hj
  have w := (traced e t 256).2 (all_iff.mp h _ ht) j hj
  simp only [atStep,Bool.and_eq_true,Z.sameNat_eq] at w
  rw [table_eq,tab_get _ ht,encodedRow,tab_get _ hj]
  exact w

end Digits
end OrbitPanel
