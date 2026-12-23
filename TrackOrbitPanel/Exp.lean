module
import all Init.Data.Range.Basic
public import TrackOrbitPanel.Products
import all TrackOrbitPanel.Products
@[expose] public section


/-! Exact fine-grid exponential. All loops below correspond to the same
cutoffs, guards and rounding as the original interval algorithm. -/
namespace OrbitPanel
open SPA

set_option maxHeartbeats 100000
set_option maxRecDepth 8192

theorem advance {S : Type} (f : ℕ → S → Id (ForInStep S)) (a : ℕ → S)
    (b n : ℕ) (h : ∀ i, b ≤ i → i < b+n → f i (a i) = .yield (a (i+1))) :
    forIn (m:=Id) (List.range' b n 1) (a b) f = a (b+n) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons,h b le_rfl (by omega)]
    rw [show b+(n+1)=b+1+n by omega]
    exact ih (b+1) fun i l r => h i (by omega) (by omega)

theorem advanceZero {S : Type} (f : ℕ → S → Id (ForInStep S)) (a : ℕ → S)
    (n : ℕ) (h : ∀ i, i < n → f i (a i) = .yield (a (i+1))) :
    forIn (m:=Id) [:n] (a 0) f = a n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using advance f a 0 n (fun i _ hi => h i (by omega))

namespace Exponential

def tiny := Z.pos (Nat.pow 2 379)
def cap := Z.pos (Nat.shiftLeft 384 384)

theorem tiny_eq : tiny.val=unit/32 := by decide
theorem cap_eq : cap.val=(bits:ℤ)*unit := by decide

private abbrev H := MProd ℕ I
private abbrev S := MProd I I

private def half (_ : ℕ) (s : H) : Id (ForInStep H) :=
  if s.2.hi ≤ unit/32 then .done s else .yield ⟨s.1+1,overNat s.2 2⟩

private def term (v : I) (j : ℕ) (s : S) : Id (ForInStep S) :=
  let p := overNat (mul s.2 v) j
  .yield ⟨add s.1 p,p⟩

private def terms (v : I) : I :=
  (forIn (m:=Id) [1:57] (⟨one,one⟩ : S) (term v)).1

private def square (_ : ℕ) (s : I) : Id (ForInStep I) := .yield (mul s s)

private def finish (a : I) (s : H) : I :=
  if s.2.hi>unit/32 then invalid else
  let b := recipPos (add (terms s.2) ⟨0,1⟩)
  let y := forIn (m:=Id) [:s.1] b square
  if !ok y then invalid else if a.lo < -((bits:ℤ)*unit) then ⟨0,y.hi⟩ else y

private theorem repr (a : I) :
    expNeg a = (if (!ok a || decide (a.hi>0))=true then invalid else
     if a.hi≤ -((bits:ℤ)*unit) then ⟨0,1⟩ else
     finish a (forIn (m:=Id) [:20]
       (⟨0,⟨-a.hi,min (-a.lo) ((bits:ℤ)*unit)⟩⟩ : H) half)) := rfl

def halves : ℕ → ℕ × R → ℕ × R
  | 0,s => s
  | n+1,s =>
    bif s.2.h.le tiny then s
    else halves n (Nat.add s.1 1,s.2.over 2)

def sums (x : R) (n : ℕ) : R × R :=
  iter n (R.one,R.one) fun j a =>
    let p := (a.2.mul x).over (Nat.add j 1)
    (a.1.add p,p)

def squares (x : R) (n : ℕ) := iter n x fun _ a => a.mul a

def finishFast (a : R) (s : ℕ × R) :=
  bif tiny.lt s.2.h then R.bad else
  let b := ((sums s.2 56).1.add (R.positive 0 1)).reciprocal
  let y := squares b s.1
  bif !y.good then R.bad else
  bif a.l.lt cap.neg then ⟨Z.pos 0,y.h⟩ else y

def fast (a : R) :=
  bif !a.good || (Z.pos 0).lt a.h then R.bad else
  bif a.h.le cap.neg then R.positive 0 1 else
  finishFast a (halves 20 (0,⟨a.h.neg,a.l.neg.lower cap⟩))

private def readH (s : ℕ × R) : H := ⟨s.1,s.2.asI⟩
private def readS (s : R × R) : S := ⟨s.1.asI,s.2.asI⟩

private theorem halves_eq (b n : ℕ) (s : ℕ × R) :
    readH (halves n s)=forIn (m:=Id) (List.range' b n 1) (readH s) half := by
  induction n generalizing b s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    simp only [halves,Bool.cond_eq_ite,Z.le_true,tiny_eq,half,readH]
    change (readH (if s.2.h.val≤unit/32 then s else _)) = _
    by_cases h : s.2.h.val ≤ unit/32
    · simp [readH,h,show s.2.asI.hi ≤ unit/32 from h]
      rfl
    · have h' : ¬s.2.asI.hi ≤ unit/32 := h
      erw [if_neg h,if_neg h']
      simpa only [readH,R.over_eq] using! ih (b+1) (Nat.add s.1 1,s.2.over 2)

private theorem sums_all (x : R) (n : ℕ) :
    readS (sums x n)=forIn (m:=Id) (List.range' 1 n 1) (⟨one,one⟩ : S) (term x.asI) := by
  let a := fun i => readS (sums x (i-1))
  have p := advance (term x.asI) a 1 n (by
    intro i l _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    simp only [a,readS,term,sums,Nat.add_sub_cancel,iter_succ,
      R.add_eq,R.over_eq,R.mul_eq]
    rfl)
  have st : a 1=⟨one,one⟩ := by simp [a,readS,sums,iter_zero]
  rw [st] at p
  have out : a (1+n)=readS (sums x n) := by simp [a]
  rw [out] at p
  exact p.symm

private theorem sums_eq (x : R) : (sums x 56).1.asI=terms x.asI := by
  unfold terms
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change (sums x 56).1.asI=(forIn (m:=Id) (List.range' 1 56 1) (⟨one,one⟩ : S) (term x.asI)).1
  rw [←sums_all]
  rfl

private theorem squares_eq (x : R) (n : ℕ) :
    (squares x n).asI=forIn (m:=Id) [:n] x.asI square := by
  exact (advanceZero square (fun i => (squares x i).asI) n (by
    intro i _
    simp only [square,squares,iter_succ,R.mul_eq])).symm

private theorem finish_eq (x : R) (s : ℕ × R) : (finishFast x s).asI=finish x.asI (readH s) := by
  have H (a : R) : a.h.val=a.asI.hi := rfl
  have L (a : R) : a.l.val=a.asI.lo := rfl
  have z : (R.positive 0 1).asI = ⟨0,1⟩ := by simp [R.positive]
  simp only [finishFast,finish,readH,Bool.cond_eq_ite,Z.lt_true,tiny_eq,H s.2,gt_iff_lt]
  split
  · exact R.asI_bad
  · simp only [R.good_eq,squares_eq,R.reciprocal_eq,R.add_eq,sums_eq,z,Z.val_neg,cap_eq,L x]
    split
    · rename_i h; erw [if_pos h]; exact R.asI_bad
    · split
      · rw [R.asI_mk,Z.val_pos,Nat.cast_zero,H]
        simp only [squares_eq,R.reciprocal_eq,R.add_eq,sums_eq,z]
      · simp only [squares_eq,R.reciprocal_eq,R.add_eq,sums_eq,z]

theorem fast_eq (x : R) : (fast x).asI=expNeg x.asI := by
  have H (a : R) : a.h.val=a.asI.hi := rfl
  have L (a : R) : a.l.val=a.asI.lo := rfl
  simp only [fast,repr,Bool.cond_eq_ite,R.good_eq,Bool.or_eq_true,Z.lt_true,Z.val_pos,
    Nat.cast_zero,H,Z.le_true,Z.val_neg,cap_eq,decide_eq_true_eq,gt_iff_lt]
  split
  · exact R.asI_bad
  · split
    · simp [R.positive]
    · rw [finish_eq,halves_eq 0,Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [readH,R.asI_mk,Z.val_neg,Z.val_lower,cap_eq,H,L]
      rfl

end Exponential
end OrbitPanel

