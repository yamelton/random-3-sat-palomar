module
public import TrackBatch.GramTests
import all TrackBatch.GramTests
@[expose] public section


/-! A verified, reusable replay of the exact ThreeSat.Linear checker. -/
namespace TrackBatch.Gram
open ThreeSat.Linear Radix

set_option maxHeartbeats 150000

def allBelow (f : Nat → Bool) (n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun j b => b && f j) n

theorem allBelow_true {f : Nat → Bool} {n : Nat} :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change (allBelow f n && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl,hr⟩ i hi
      obtain h|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact hl _ h
      · exact hr
    · exact fun h => ⟨fun i hi => h i (by omega), h n (Nat.lt_succ_self _)⟩

def rowOK (H : Matrix) (n : Nat) (s e : Int) (p : Plan) (i : Nat) : Bool :=
  let a := front p i
  rowValid n p i &&
  allBelow (fun j =>
    let b := back p j
    sideTest (H i j) (H j i) (digit p i j) (digit p j j)
      (pos 96 n bias bias a b) (neg bias bias a b) e.toNat) i &&
  diagTest (H i i) (digit p i i)
    (pos 96 n bias bias a (back p i)) (neg bias bias a (back p i)) s e

def dimensions (n : Nat) (e : Int) : Bool := decide (0 < n ∧ n < 4096 ∧ 0 ≤ e)

def verify (H : Matrix) (n : Nat) (s e : Int) (p : Plan) :=
  dimensions n e && allBelow (rowOK H n s e p) n

theorem verified {H : Matrix} {n : Nat} {s e : Int} {p : Plan}
    (ok : verify H n s e p = true) : Laws n (decode H) s e (coeff p) := by
  simp only [verify,Bool.and_eq_true,dimensions,decide_eq_true_eq,allBelow_true,rowOK] at ok
  obtain ⟨⟨hn,hu,he⟩,rows⟩ := ok
  have fullEq (i j : Nat) (hi : i < n) (hj : j < n) :=
    packed_full hn hu (rows i hi).1.1 (rows j hj).1.1
  have side (i : Nat) (hi : i < n) (j : Nat) (hj : j < i) :
      wrap ((decode H i j - wrap (initial n (coeff p) i j) +
          coeff p j j / 2) / coeff p j j) = coeff p i j ∧
      ((decode H i j - full n (coeff p) i j).natAbs : Int) ≤ e ∧
      ((decode H j i - full n (coeff p) i j).natAbs : Int) ≤ e := by
    rw [initial,fullEq i j hi (hj.trans hi)]
    exact side_ok he (digit_bound p i j) ((rows i hi).1.2 j hj)
  have diagonal (i : Nat) (hi : i < n) :
      wrap (pivot (decode H i i - s - wrap (initial n (coeff p) i i)) 8) = coeff p i i ∧
      ((decode H i i - full n (coeff p) i i - s).natAbs : Int) ≤ e := by
    rw [initial,fullEq i i hi hi]
    exact diag_ok (digit_bound p i i) (rows i hi).2
  refine ⟨fun i _ j _ => coeff_upper p i j,
      fun i hi j hj => (side i hi j hj).1,
      fun i hi => (diagonal i hi).1, ?_⟩
  intro i hi j hj
  rcases Nat.lt_trichotomy i j with hij|rfl|hji
  · rw [delta,if_neg hij.ne,sub_zero,full_comm]
    exact (side j hj i hij).2.2
  · rw [delta,if_pos rfl]
    exact (diagonal i hi).2
  · rw [delta,if_neg hji.ne',sub_zero]
    exact (side i hi j hji).2.1

theorem replay (H : Matrix) (n : Nat) (s e : Int) (p : Plan)
    (ok : verify H n s e p = true) : check n (decode H) s e = true :=
  (verified ok).replay

theorem replay_of_eq (H : Matrix) (n : Nat) (s e : Int) (p : Plan)
    (ok : verify H n s e p = true) {h : Grid}
    (he : ∀ i < n, ∀ j < n, decode H i j = h i j) : check n h s e = true :=
  ((verified ok).congr he).replay

theorem allEmpty (f : Nat → Bool) : allBelow f 0 = true := rfl

theorem extend (f : Nat → Bool) (n : Nat) (h : allBelow f n = true) (k : f n = true) :
    allBelow f (n+1) = true := by
  change (allBelow f n && f n) = true
  rw [h,k]
  rfl

theorem combine (H : Matrix) (n : Nat) (s e : Int) (p : Plan)
    (h : dimensions n e = true) (hr : allBelow (rowOK H n s e p) n = true) :
    verify H n s e p = true := by rw [verify,h,hr]; rfl

#print axioms TrackBatch.Gram.replay
#print axioms TrackBatch.Gram.replay_of_eq
end TrackBatch.Gram
