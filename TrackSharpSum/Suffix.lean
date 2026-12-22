module
public import TrackSharpSum.Words
import all TrackSharpSum.Words
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
@[expose] public section


/-! A suffix starts at an even width divisible by twenty. The selected
widths stay below 2001. Compute both suffix tables by subtracting each
successive integer mass, and check the final remainder is zero. -/
namespace TrackSharpSum
open ThreeSat ThreeSat.Radar TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def allowed (i : Nat) := Nat.ble i 2000 && Nat.beq (i%20) 0

def fee (d : Nat) (x : Item) := x.wt^2 * Int.ofNat (capNum (x.key.1+d))
def rear (d i : Nat) := fee d (item (beam rearData i))

private def inspect (z i : Nat) (s : Int) :=
  bif allowed i then decide (read z i = s) else true

noncomputable def trace (d z : Nat) (xs : List Item) : Nat → Int → Bool :=
  List.rec (motive:=fun _ => Nat → Int → Bool)
    (fun i s => inspect z i s && decide (s=0))
    (fun x _ ih i s => inspect z i s && ih (i+1) (s-fee d x)) xs

private theorem inspect_sound {z i : Nat} {s : Int}
    (h : inspect z i s=true) (e : allowed i=true) : read z i=s := by
  rw [inspect,e] at h
  exact of_decide_eq_true h

private theorem trace_sound {d z : Nat} {xs : List Item} {i : Nat} {s : Int}
    (h : trace d z xs i s=true) :
    s=(xs.map (fee d)).sum ∧ ∀ j ≤ xs.length, allowed (i+j)=true →
      read z (i+j)=s-((xs.map (fee d)).take j).sum := by
  induction xs generalizing i s with
  | nil =>
    change (inspect z i s && decide (s=0))=true at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · simpa using h.2
    intro j hj he
    have e : j=0 := by simpa using hj
    subst j
    simpa using inspect_sound h.1 he
  | cons x xs ih =>
    change (inspect z i s && trace d z xs (i+1) (s-fee d x))=true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨eq,values⟩ := ih h.2
    constructor
    · rw [List.map_cons,List.sum_cons]; omega
    intro j hj he
    cases j with
    | zero => simpa using inspect_sound h.1 he
    | succ j =>
      have e : i+j.succ=i+1+j := by omega
      rw [e] at he ⊢
      rw [values j (Nat.le_of_succ_le_succ hj) he,List.map_cons,List.take_succ_cons,List.sum_cons]
      omega

private theorem total_fee (d w : Nat) (hw : w≤11200) :
    Radar.total w (rear d)=((rearItems.map (fee d)).take w).sum := by
  have he : w≤rearData.size := by rw [rear_size]; exact hw
  rw [total_list,← rear_items,← list_items,List.map_map,← List.map_take,List.take_range,
    Nat.min_eq_left he]
  rfl

theorem suffix_checked (d z : Nat)
    (h : trace d z rearItems 0 (read z 0)=true)
    (w : Nat) (hw : allowed w=true) : suffix (rear d) w=read z w := by
  have e : rearItems.length=11200 := by rw [← rear_items,size_items,rear_size]
  have hw' : w≤11200 := by
    have hh := hw
    rw [allowed,Bool.and_eq_true,Nat.ble_eq] at hh
    omega
  obtain ⟨ht,hv⟩ := trace_sound h
  have hu := hv w (by rw [e]; exact hw') (by rw [Nat.zero_add]; exact hw)
  rw [Nat.zero_add,ht] at hu
  rw [suffix,total_fee _ _ (Nat.le_refl _),total_fee _ _ hw',
    List.take_of_length_le (by rw [List.length_map,e]; exact Nat.le_refl _)]
  exact hu.symm

#print axioms suffix_checked
end TrackSharpSum


