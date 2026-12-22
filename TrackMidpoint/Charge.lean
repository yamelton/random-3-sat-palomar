module
public import TrackMidpoint.ChargeBeam
import all TrackMidpoint.ChargeBeam
@[expose] public section


/-! Aggregate the exact per-coordinate bounds. On a paired chart, visit
only the first row of each pair and double the accumulated cost. -/
namespace TrackMidpoint.Charge
open ThreeSat ThreeSat.Enclosure ThreeSat.Radar TrackBatch

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def visit (both : Bool) (f : PackedBeam → Nat) : List PackedBeam → Bool → Nat :=
  List.rec (motive := fun _ => Bool → Nat) (fun _ => 0)
    (fun p _ ih take => bif take then Nat.add (f p) (ih (!both)) else ih true)

noncomputable def bound (both : Bool) (f : PackedBeam → Nat) (xs : List PackedBeam) :=
  let s := visit both f xs true
  bif both then Nat.add s s else s

theorem bound_single (f : PackedBeam → Nat) (q : PackedBeam) (xs : List PackedBeam) :
    bound false f (q::xs) = f q + bound false f xs := rfl

theorem bound_pair (f : PackedBeam → Nat) (p q : PackedBeam) (xs : List PackedBeam) :
    bound true f (p::q::xs) = f p + f p + bound true f xs := by
  let t := visit true f xs true
  change f p+t+(f p+t) = f p+f p+(t+t)
  omega

theorem bound_append (both : Bool) (f : PackedBeam → Nat) (xs ys : List PackedBeam)
    (h : both = true → xs.length%2 = 0) :
    bound both f (xs++ys) = bound both f xs + bound both f ys := by
  cases both with
  | false =>
    clear h
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih => rw [List.cons_append,bound_single,bound_single,ih,Nat.add_assoc]
  | true =>
    have he := h rfl
    clear h
    induction xs using List.twoStepInduction with
    | nil => exact (Nat.zero_add _).symm
    | singleton x => simp at he
    | cons_cons x z xs ih =>
      have hx : xs.length%2 = 0 := by
        simp only [List.length_cons] at he
        omega
      rw [List.cons_append,List.cons_append,bound_pair,bound_pair,ih hx,Nat.add_assoc]
      omega

theorem list_bound {n : Nat} {V : Linear.Big} {y : Radix.Data} {b : Box} {B : Nat}
    {R : Array Box} {T : Array CBox} {h u v : Nat → Nat}
    (hn : 0 < n) (hu : n ≤ 166) (hy : VectorOK n y V)
    (ht : Tables R T h u v) (hb : Positive b B 2)
    (both : Bool) (rs : List Row) (xs : List PackedBeam)
    (hr : List.Forall₂ (Agreement n) (beams both rs) xs)
    (hf : (beams both rs).all (fits n) = true) :
    ((beams both rs).map (billAt n V R T b)).sum ≤
      (bound both (estimate n y h u v B) xs : Int) := by
  induction rs generalizing xs with
  | nil =>
    have he : xs = [] := List.forall₂_nil_left_iff.mp hr
    subst xs
    cases both <;> exact le_refl _
  | cons r rs ih =>
    cases both with
    | false =>
      have he : beams false (r::rs) = r.decode :: beams false rs := by simp [beams,pair]
      rw [he] at hr hf ⊢
      rw [List.all_cons,Bool.and_eq_true] at hf
      cases hr with
      | cons h₁ h₂ =>
        rw [List.map_cons,List.sum_cons,bound_single,Int.natCast_add]
        exact add_le_add (charge_both hn hu hy ht hb h₁ hf.1).1 (ih _ h₂ hf.2)
    | true =>
      have he : beams true (r::rs) = r.decode :: mirror r.decode :: beams true rs := by
        simp [beams,pair]
      rw [he] at hr hf ⊢
      rw [List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at hf
      cases hr with
      | cons h₁ h₂ =>
        cases h₂ with
        | cons _ h₃ =>
          rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,bound_pair,
            Int.natCast_add,Int.natCast_add,Int.add_assoc]
          obtain ⟨ha,hc⟩ := charge_both hn hu hy ht hb h₁ hf.1
          exact add_le_add ha (add_le_add hc (ih _ h₃ hf.2.2))

theorem prepare_at (n : Nat) (A : Chart) (i : Nat) (hi : i < A.size) :
    Radar.get (prepare n A) i = parts n (beam A i) := by
  rw [Radar.get,prepare,Array.getD_eq_getD_getElem?,Array.getElem?_map,
    Array.getElem?_eq_getElem hi,beam,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi]
  rfl

theorem total_bill (n : Nat) (V : Linear.Big) (A : Chart) (R : Array Box) (T : Array CBox) (b : Box) :
    total A.size (fun i => charge (Linear.split n radix V) (Radar.get (prepare n A) i)
      (target R T b (beam A i))) = (A.toList.map (billAt n V R T b)).sum := by
  rw [total_list,← list_beams A,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [prepare_at n A i (List.mem_range.mp hi)]
  rfl

theorem ready_rows {n : Nat} {A : Chart} (h : ready n A = true) :
    A.toList.all (fits n) = true := by
  rw [← list_beams,List.all_map]
  rw [ready,Bool.and_eq_true] at h
  exact h.2

def vectorData (a : Bool) (L : Packet.Nodes) (x : Box) :=
  (project a L (-x).evalExp).map center

def baseValue (a : Bool) (x : Box) := if a then (-x).evalExp else (0:Box)

theorem bill_eq (a : Bool) (L : Packet.Nodes) (A : Chart) (x : Box) :
    (bill a L A (prepare L.size A) x).2 =
    (A.toList.map (billAt L.size (vectorData a L x) (expo a x) (phase x) (baseValue a x))).sum :=
  total_bill L.size (vectorData a L x) A (expo a x) (phase x) (baseValue a x)

theorem bill_bound {a both : Bool} {A : Chart} {rs : List Row} {xs : List PackedBeam}
    {x : Box} {L : Packet.Nodes} {y : Radix.Data} {B : Nat} {h u v : Nat → Nat}
    (hn : 0 < L.size) (hu : L.size ≤ 166) (he : A = chart both rs)
    (hr : Representation L.size A xs) (hf : ready L.size A = true)
    (hy : VectorOK L.size y (vectorData a L x))
    (ht : Tables (expo a x) (phase x) h u v) (hb : Positive (baseValue a x) B 2) :
    (bill a L A (prepare L.size A) x).2 ≤
      (bound both (estimate L.size y h u v B) xs : Int) := by
  have ha := hr.rows
  have hh := ready_rows hf
  rw [bill_eq]
  rw [he,chart,List.toList_toArray] at ha hh ⊢
  exact list_bound hn hu hy ht hb both rs xs ha hh

def allowance (a : Bool) : Nat := ((if a then 60 else 3)^2 * 2^520) / 10^22

theorem allowance_ok (a : Bool) :
    (allowance a:Int) * 10^22 ≤ (D * cutoff a)^2 := by cases a <;> decide

theorem attempt_of {a both : Bool} {A : Chart} {rs : List Row} {xs : List PackedBeam}
    {x : Box} {L : Packet.Nodes} {y : Radix.Data} {B : Nat} {h u v : Nat → Nat}
    (hn : 0 < L.size) (hu : L.size ≤ 166) (he : A = chart both rs)
    (hr : Representation L.size A xs) (hf : ready L.size A = true)
    (hy : VectorOK L.size y (vectorData a L x))
    (ht : Tables (expo a x) (phase x) h u v) (hb : Positive (baseValue a x) B 2)
    (hy' : (project a L (-x).evalExp).all tight = true)
    (hc : bound both (estimate L.size y h u v B) xs ≤ allowance a) :
    attempt a L A (prepare L.size A) x = true := by
  have hh := bill_bound hn hu he hr hf hy ht hb
  have h₁ := hh.trans (Int.ofNat_le.mpr hc)
  rw [attempt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hy',le_trans (mul_le_mul_of_nonneg_right h₁ (by decide)) (allowance_ok a)⟩

end TrackMidpoint.Charge

#print axioms TrackMidpoint.Charge.attempt_of
