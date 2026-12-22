module
public import TrackMidpoint.Lanes
import all TrackMidpoint.Lanes
public import TrackBatch.Gram
import all TrackBatch.Gram
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section


/-! The second row in a triangular Gram product vanishes after its
diagonal. Cutting the two packed words at this point preserves the full
entry and reduces the number of large-integer multiplications. -/
namespace TrackMidpoint.GramPrefix
open TrackBatch Radix Gram Finset
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

def left (k : Nat) (x : Data) : Data :=
  let v := Nat.land x.word (Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 k)) 1)
  ⟨v,Nat.mod v 79228162514264337593543950335⟩

def right (n k : Nat) (x : Data) : Data :=
  let m := Nat.sub n k
  ⟨Nat.shiftRight x.word (Nat.mul 96 m), Nat.sub x.total (Nat.mul bias m)⟩

theorem mod_total (n : Nat) (f : Nat → Nat) :
    forward 96 n f % (2^96-1) = (∑ i ∈ range n, f i) % (2^96-1) := by
  induction n generalizing f with
  | zero => simp [forward]
  | succ n ih =>
    rw [Nat.add_comm n 1,Lanes.append,sum_range_add,
      show forward 96 1 f = f 0 by simp [forward],pow_one,Nat.add_mod,
      Nat.mul_mod,ih,show 2^96 % (2^96-1) = 1 by decide,Nat.mul_one,Nat.mod_mod]
    simp only [sum_range_one]
    exact (Nat.add_mod _ _ _).symm

theorem left_pack {n k : Nat} {f : Nat → Nat} (hn : n < 4096) (hk : k ≤ n)
    (hf : ∀ i < n, f i ≤ cap) :
    left k (packed false 96 n f) = packed false 96 k f := by
  have he := Lanes.append 96 k (n-k) f
  rw [Nat.add_sub_of_le hk] at he
  have hu : forward 96 k f < (2^96)^k :=
    Lanes.upper (fun i hi => lt_of_le_of_lt (hf i (lt_of_lt_of_le hi hk)) (by decide))
  have hs : ∑ i ∈ range k, f i < 2^96-1 := by
    calc
      _ ≤ ∑ _ ∈ range k, cap := sum_le_sum fun i hi => hf i (lt_of_lt_of_le (mem_range.mp hi) hk)
      _ = k*cap := by simp
      _ ≤ 4096*cap := Nat.mul_le_mul_right _ (by omega)
      _ < _ := by decide
  let v := forward 96 n f &&& ((1 <<< (96*k))-1)
  have hv : v = forward 96 k f := by
    unfold v
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul,he,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu]
  change Data.mk v (v % (2^96-1)) = _
  rw [hv,mod_total,Nat.mod_eq_of_lt hs]
  rfl

theorem backward_forward (w n : Nat) (f : Nat → Nat) :
    backward w n f = forward w n (fun i => f (n-1-i)) := by
  unfold backward forward
  rw [← sum_range_reflect (fun i => f i * base w ^ (n-1-i)) n]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [show n-1-(n-1-i) = i by omega]

private theorem bound (m : Nat) : backward 96 m (fun _ => bias) < (2^96)^m := by
  rw [backward_forward]
  exact Lanes.upper (fun _ _ => show bias < 2^96 from by decide)

theorem right_pack {n k : Nat} {f : Nat → Nat} (hk : k ≤ n)
    (hf : ∀ i, k ≤ i → i < n → f i = bias) :
    right n k (packed true 96 n f) = packed true 96 k f := by
  have he := packed_add true 96 k (n-k) f
  rw [Nat.add_sub_of_le hk] at he
  have tail : packed true 96 (n-k) (fun i => f (k+i)) =
      packed true 96 (n-k) (fun _ => bias) :=
    packed_ext _ _ _ fun i hi => hf (k+i) (by omega) (by omega)
  rw [tail] at he
  rw [he]
  change Data.mk
    ((((backward 96 k f) <<< (96*(n-k))) + backward 96 (n-k) (fun _ => bias)) >>> (96*(n-k)))
    ((∑ i ∈ range k, f i) + (∑ _ ∈ range (n-k),bias) - bias*(n-k)) = _
  rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pow_mul,Nat.add_comm,
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (bound _),Nat.zero_add,
    show ∑ _ ∈ range (n-k),bias = bias*(n-k) by simp [Nat.mul_comm],Nat.add_sub_cancel]
  rfl

theorem prefix_full {n : Nat} {p : Plan} {i j : Nat}
    (hu : n < 4096) (hj : j < n) (ha : rowValid n p i = true) (hb : rowValid n p j = true) :
    full n (coeff p) i j =
      inner 96 (j+1) bias bias (left (j+1) (front p i)) (right n (j+1) (back p j)) := by
  have hw : (j+1)*(j+1)*(cap*cap) < base 96 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (show j+1 ≤ 4096 by omega) (show j+1 ≤ 4096 by omega))) (by decide +kernel)
  have hx : Represents false 96 (j+1) bias cap (left (j+1) (front p i)) (coeff p i) := by
    obtain ⟨f,he,hf⟩ := (rowValid_sound hu ha).1
    rw [he]
    exact ⟨f,left_pack hu hj (fun k hk => (hf k hk).1),fun k hk => hf k (lt_of_lt_of_le hk hj)⟩
  have hy : Represents true 96 (j+1) bias cap (right n (j+1) (back p j)) (coeff p j) := by
    obtain ⟨f,he,hf⟩ := (rowValid_sound hu hb).2
    rw [he]
    have hz (k : Nat) (h : j+1 ≤ k) (hk : k < n) : f k = bias := by
      have := (hf k hk).2
      rw [coeff_upper p j k h,zero_add] at this
      exact Int.ofNat_inj.mp this
    exact ⟨f,right_pack hj hz,fun k hk => hf k (lt_of_lt_of_le hk hj)⟩
  rw [inner_eq (Nat.zero_lt_succ _) hw hx hy]
  refine (sum_subset (range_mono (show j+1 ≤ n from hj)) ?_).symm
  intro k hk hk'
  have : j < k := by simp only [mem_range] at hk'; omega
  rw [coeff_upper p j k this,mul_zero]

#print axioms prefix_full
end TrackMidpoint.GramPrefix
