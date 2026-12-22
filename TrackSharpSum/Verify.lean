module
public import TrackSharpSum.SuffixData
import all TrackSharpSum.SuffixData
public import TrackSharpFront.Keys
import all TrackSharpFront.Keys
@[expose] public section


/-! The exact integer charge is one front amount times the appropriate
rear suffix in each row. This is the two-table formula with one zero term. -/
namespace TrackSharpSum
open ThreeSat TrackMidpoint TrackSharpFront
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def scan (p : Nat → Bool) (n : Nat) :=
  Nat.rec (motive:=fun _ => Bool) true (fun i r => r && p i) n

theorem scan_sound (p : Nat → Bool) {n : Nat} (h : scan p n=true) {i : Nat}
    (hi : i<n) : p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (scan p n && p n)=true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
    · exact ih h.1 a
    · exact h.2

def sum (p : Nat → Int) (n : Nat) :=
  Nat.rec (motive:=fun _ => Int) 0 (fun i r => r + p i) n

private theorem snoc (xs : List Int) (y : Int) :
    (xs ++ [y]).sum=xs.sum+y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

theorem sum_eq (p : Nat → Int) (n : Nat) : sum p n=Radar.total n p := by
  rw [total_list]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,snoc,← ih]
    rfl

noncomputable def charged (pol : Bool) (e n : Nat) (m : Nat → Nat) (i : Nat) :=
  let x := face i
  let z := if x.key.1=0 then word0 else word1
  price pol e x * read z (width n m i)

def limits (s : Nat) (m : Nat → Nat) (i : Nat) :=
  Nat.ble (m i) s && allowed (m i)

private theorem active {n s : Nat} {m : Nat → Nat}
    (h : scan (limits s m) n=true) (i : Nat) : allowed (width n m i)=true := by
  by_cases e : i<n
  · have hi := scan_sound _ h e
    rw [limits,Bool.and_eq_true] at hi
    rw [width,Nat.blt_eq.mpr e]
    exact hi.2
  rw [width,show Nat.blt i n=false from Bool.eq_false_iff.mpr (fun x => e (Nat.blt_eq.mp x))]
  rfl

theorem amount_eq (pol : Bool) (e n s : Nat) (m : Nat → Nat)
    (h : scan (limits s m) n=true) :
    sum (charged pol e n m) 3400 = loss n m (f0 pol e) (f1 pol e) (rear 0) (rear 1) := by
  rw [sum_eq,loss]
  apply congrArg (Radar.total 3400)
  funext i
  have he := active h i
  rw [suffix0 _ he,suffix1 _ he]
  unfold charged f0 f1
  by_cases h0 : (face i).key.1=0
  · simp only [h0,if_true,Int.zero_mul,Int.add_zero]
  · simp only [h0,if_false,Int.zero_mul,Int.zero_add]

def Verified (pol : Bool) (e n s : Nat) (m : Nat → Nat) (k : Int) : Prop :=
  (∀ i < n, m i ≤ s) ∧ Budget n m k (f0 pol e) (f1 pol e) (rear 0) (rear 1)

theorem verify (pol : Bool) (e n s : Nat) (m : Nat → Nat) (k : Int)
    (hn : n ≤ 3400)
    (h : scan (limits s m) n=true)
    (hk : sum (charged pol e n m) 3400 ≤ allowance k) :
    Verified pol e n s m k := by
  have bounds (i : Nat) (hi : i<n) : m i≤s ∧ m i≤11200 ∧ m i%2=0 := by
    have hh := scan_sound _ h hi
    rw [limits,Bool.and_eq_true,Nat.ble_eq,allowed,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hh
    have he : m i%2=0 := by
      rw [← Nat.mod_mod_of_dvd _ (show 2∣20 by decide),hh.2.2]
    exact ⟨hh.1,by omega,he⟩
  rw [amount_eq pol e n s m h] at hk
  exact ⟨fun i hi => (bounds i hi).1,hn,fun i hi => (bounds i hi).2,hk⟩

#print axioms verify
end TrackSharpSum


