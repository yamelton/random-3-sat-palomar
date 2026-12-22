module
public import TrackMidpoint.Header
import all TrackMidpoint.Header
@[expose] public section


/-! Reject an entry if its bit is already present. The proof does not
assume that all possible keys would have different bit positions. -/
namespace TrackMidpoint
open ThreeSat.Weights

def slot (p : Key) := 512*p.1 + (p.2+256).toNat
def mark (p : Key) := 1 <<< slot p

noncomputable def scan : List Item → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih m =>
      Nat.beq (Nat.land m (mark x.key)) 0 && ih (Nat.lor m (mark x.key)))

theorem marked (p : Key) : (mark p).testBit (slot p) = true := by
  rw [mark,Nat.testBit_shiftLeft,Nat.sub_self,Nat.testBit_one_zero]
  simp

theorem scan_sound (xs : List Item) (mask : Nat) (h : scan xs mask = true) :
    (xs.map Item.key).Nodup ∧ ∀ p ∈ xs.map Item.key, mask.testBit (slot p) = false := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    change (Nat.beq (mask &&& mark x.key) 0 && scan xs (mask ||| mark x.key)) = true at h
    rw [Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨hu,ht⟩ := ih _ h.2
    rw [List.map_cons,List.nodup_cons,List.forall_mem_cons]
    refine ⟨⟨?_, hu⟩, ?_, ?_⟩
    · intro hm
      have hh := ht x.key hm
      rw [Nat.testBit_or,marked,Bool.or_true] at hh
      contradiction
    · have hh := congrArg (fun m => Nat.testBit m (slot x.key)) h.1
      dsimp only at hh
      rw [Nat.testBit_and,marked,Bool.and_true,Nat.zero_testBit] at hh
      exact hh
    · intro p hp
      have hh := ht p hp
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at hh
      exact hh.1

theorem unique {xs : List Item} (h : scan xs 0 = true) :
    (xs.map Item.key).Nodup := (scan_sound xs 0 h).1

end TrackMidpoint
