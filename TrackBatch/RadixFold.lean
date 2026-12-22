module
public import TrackBatch.Radix
import all TrackBatch.Radix
@[expose] public section


/-! Blockwise construction of packed vectors. A power-of-two block
is combined as a balanced tree so the kernel need not retain one long
integer for every prefix of the vector. -/
namespace TrackBatch.Radix
open Finset

def join (back : Bool) (w n m : Nat) (x y : Data) : Data :=
  ⟨bif back then Nat.add (Nat.shiftLeft x.word (Nat.mul w m)) y.word
             else Nat.add x.word (Nat.shiftLeft y.word (Nat.mul w n)),
    Nat.add x.total y.total⟩

theorem packed_add (back : Bool) (w n m : Nat) (f : Nat → Nat) :
    packed back w (n+m) f =
      join back w n m (packed back w n f) (packed back w m (fun i => f (n+i))) := by
  have hf : forward w (n+m) f =
      forward w n f + forward w m (fun i => f (n+i)) * base w ^ n := by
    unfold forward
    rw [sum_range_add, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  have hb : backward w (n+m) f =
      backward w n f * base w ^ m + backward w m (fun i => f (n+i)) := by
    unfold backward
    rw [sum_range_add, sum_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        rw [show n + m - 1 - i = (n-1-i) + m by omega, pow_add, mul_assoc]
    · exact sum_congr rfl fun i hi => by rw [show n + m - 1 - (n+i) = m-1-i by omega]
  have sh (x k : Nat) : Nat.shiftLeft x (Nat.mul w k) = x * base w ^ k := by
    change x <<< (w*k) = _
    rw [Nat.shiftLeft_eq, pow_mul]
    rfl
  cases back <;> simp only [packed, join, Bool.false_eq_true, if_true,
    if_false, cond_true, cond_false, hf, hb, sh, sum_range_add] <;> rfl

theorem packed_one (back : Bool) (w : Nat) (f : Nat → Nat) :
    packed back w 1 f = ⟨f 0, f 0⟩ := by
  simp [packed,forward,backward]

theorem packed_ext (back : Bool) (w n : Nat) {f g : Nat → Nat}
    (h : ∀ i < n, f i = g i) : packed back w n f = packed back w n g := by
  unfold packed forward backward
  congr 1
  · split <;> exact sum_congr rfl fun i hi => by rw [h _ (mem_range.mp hi)]
  · exact sum_congr rfl fun i hi => h _ (mem_range.mp hi)

def build (back : Bool) (w : Nat) (f : Nat → Nat) (k : Nat) : Nat → Data :=
  Nat.rec (motive := fun _ => Nat → Data)
    (fun i => ⟨f i, f i⟩)
    (fun j rec i => join back w (Nat.pow 2 j) (Nat.pow 2 j)
      (rec i) (rec (Nat.add i (Nat.pow 2 j)))) k

theorem build_eq (back : Bool) (w : Nat) (f : Nat → Nat) (k i : Nat) :
    build back w f k i = packed back w (2^k) (fun j => f (i+j)) := by
  induction k generalizing i with
  | zero => rw [pow_zero, packed_one, Nat.add_zero]; rfl
  | succ k ih =>
    change join back w (2^k) (2^k) (build back w f k i) (build back w f k (i+2^k)) = _
    rw [show 2^(k+1) = 2^k + 2^k by rw [pow_succ, Nat.mul_two], packed_add,
      ih, ih]
    simp only [Nat.add_assoc]

/-- Evaluate arbitrary length using one split per binary digit. -/
def chunks (back : Bool) (w : Nat) (f : Nat → Nat) (depth : Nat) : Nat → Nat → Data :=
  Nat.rec (motive := fun _ => Nat → Nat → Data) (fun _ _ => ⟨0,0⟩)
    (fun k rec n i => bif Nat.ble (Nat.pow 2 k) n then
        join back w (Nat.pow 2 k) (Nat.sub n (Nat.pow 2 k))
          (build back w f k i) (rec (Nat.sub n (Nat.pow 2 k)) (Nat.add i (Nat.pow 2 k)))
      else rec n i) depth

theorem chunks_eq (back : Bool) (w : Nat) (f : Nat → Nat) (depth n i : Nat)
    (hn : n < 2^depth) :
    chunks back w f depth n i = packed back w n (fun j => f (i+j)) := by
  induction depth generalizing n i with
  | zero =>
    rw [pow_zero] at hn
    obtain rfl : n = 0 := by omega
    change Data.mk 0 0 = _
    simp [packed,forward,backward]
  | succ k ih =>
    rw [pow_succ] at hn
    change (bif Nat.ble (2^k) n then
      join back w (2^k) (n-2^k)
        (build back w f k i) (chunks back w f k (n-2^k) (i+2^k))
      else chunks back w f k n i) = _
    by_cases h : 2^k ≤ n
    · rw [Nat.ble_eq_true_of_le h, cond_true, build_eq, ih _ _ (by omega)]
      conv_rhs => rw [← Nat.add_sub_of_le h, packed_add]
      simp only [Nat.add_assoc]
    · have he : Nat.ble (2^k) n = false := by simp [← Bool.not_eq_true,h]
      rw [he, cond_false]
      exact ih _ _ (by omega)

end TrackBatch.Radix
