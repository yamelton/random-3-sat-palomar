module
public import TrackBatch.Lanes
import all TrackBatch.Lanes
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section


/-! Block extraction, binary splitting and exact reversal of packed
radix vectors. Reversal uses logarithmically many swaps of adjacent
blocks, with geometrically repeated masks. -/
namespace TrackBatch.Reblock
open Radix Lanes Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem front_add (w m n : Nat) (f : Nat → Nat) :
    forward w (m+n) f = forward w m f +
      forward w n (fun j => f (m+j)) * base w ^ m := by
  unfold forward
  rw [sum_range_add,sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add];ring

theorem back_add (w m n : Nat) (f : Nat → Nat) :
    backward w (m+n) f = backward w m f * base w ^ n +
      backward w n (fun j => f (m+j)) := by
  have he := congrArg Data.word (packed_add true w m n f)
  change backward w (m+n) f = (backward w m f <<< (w*n)) +
    backward w n (fun j => f (m+j)) at he
  rw [Nat.shiftLeft_eq,pow_mul] at he
  exact he

theorem packed_groups (w m k : Nat) (f : Nat → Nat) :
    forward w (m*k) f =
      forward (w*k) m (fun i => forward w k (fun j => f (k*i+j))) := by
  induction m with
  | zero => simp [forward]
  | succ m ih =>
    rw [Nat.succ_mul,front_add,ih]
    conv_rhs => unfold forward; rw [sum_range_succ]
    have hb : base w ^ (m*k) = base (w*k)^m := by
      unfold base
      rw [Nat.mul_comm m k,pow_mul,pow_mul]
    rw [hb,Nat.mul_comm m k]
    rfl

def part (w i n z : Nat) :=
  Nat.land (Nat.shiftRight z (Nat.mul w i))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1)

theorem part_eq {w m i n : Nat} {f : Nat → Nat}
    (hi : i+n ≤ m) (hf : ∀ j < m, f j < base w) :
    part w i n (forward w m f) = forward w n (fun j => f (i+j)) := by
  have h₀ : forward w i f < base w ^ i := forward_lt fun j hj => hf j (by omega)
  have h₁ : forward w n (fun j => f (i+j)) < base w ^ n :=
    forward_lt fun j hj => hf _ (by omega)
  change ((forward w m f >>> (w*i)) &&& ((1 <<< (w*n))-1)) = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul,pow_mul]
  change forward w m f/base w^i%base w^n = _
  let a := m-(i+n)
  have he : m = i+(n+a) := by unfold a;omega
  conv_lhs => rw [he,front_add w i]
  rw [Nat.add_mul_div_right _ _ ((Nat.zero_le _).trans_lt h₀),Nat.div_eq_of_lt h₀,
    zero_add,front_add w n,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h₁]

private theorem pair (w n : Nat) (f : Nat → Nat) :
    forward w (2*n) f =
      forward (w*2) n (fun i => f (2*i)+f (2*i+1)*base w) := by
  rw [Nat.mul_comm,packed_groups]
  apply forward_congr
  intro i _
  simp [forward,sum_range_succ]

def even (w n z : Nat) := pick (Nat.mul w 2) n 0 w z
def odd (w n z : Nat) := pick (Nat.mul w 2) n w w z

theorem even_odd {w n : Nat} {f : Nat → Nat} (hf : ∀ i < 2*n, f i < base w) :
    even w n (forward w (2*n) f) = forward (w*2) n (fun i => f (2*i)) ∧
    odd w n (forward w (2*n) f) = forward (w*2) n (fun i => f (2*i+1)) := by
  let g := fun i => f (2*i)+f (2*i+1)*base w
  have hg (i : Nat) (hi : i < n) : g i < base (w*2) := by
    have hu := hf (2*i) (by omega)
    have hv := hf (2*i+1) (by omega)
    have hb : base (w*2) = base w*base w := by unfold base;rw [pow_mul,pow_two]
    rw [hb]
    exact lt_of_lt_of_le (Nat.add_lt_add_right hu _)
      (by rw [add_comm,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv)
  rw [pair]
  change pick (w*2) n 0 w (forward (w*2) n g) = _ ∧
    pick (w*2) n w w (forward (w*2) n g) = _
  rw [pick_eq (by omega) hg,pick_eq (by omega) hg]
  constructor <;> apply forward_congr <;> intro i hi
  · rw [Nat.shiftRight_zero,Nat.and_two_pow_sub_one_eq_mod]
    change (f (2*i)+f (2*i+1)*base w) % base w = _
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf _ (by omega))]
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    change ((f (2*i)+f (2*i+1)*base w)/base w)%base w = _
    have hl := hf (2*i) (by omega)
    rw [Nat.add_mul_div_right _ _ ((Nat.zero_le _).trans_lt hl),Nat.div_eq_of_lt hl,zero_add,
      Nat.mod_eq_of_lt (hf _ (by omega))]

def swap (w n z : Nat) := Nat.add (odd w n z) (Nat.shiftLeft (even w n z) w)

theorem swap_eq {w n : Nat} {f : Nat → Nat} (hf : ∀ i < 2*n, f i < base w) :
    swap w n (forward w (2*n) f) =
      forward (w*2) n (fun i => f (2*i+1)+f (2*i)*base w) := by
  obtain ⟨hl,hh⟩ := even_odd hf
  change odd w n (forward w (2*n) f) + (even w n (forward w (2*n) f) <<< w) = _
  rw [hl,hh,Nat.shiftLeft_eq,mul_comm _ (2^w),Lanes.mul,Lanes.add]
  exact forward_congr _ _ fun i _ => by rw [mul_comm (2^w)];rfl

def stages (w : Nat) : Nat → Nat → Nat → Nat
  | 0,_,z => z
  | k+1,n,z => swap (Nat.mul w (Nat.pow 2 k)) n (stages w k (Nat.mul 2 n) z)

theorem backwards_lt {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < base w) :
    backward w n f < base w^n := by
  let g := fun i => f (n-1-i)
  have he : backward w n f = forward w n g := by
    unfold backward
    rw [← sum_range_reflect]
    exact sum_congr rfl fun i hi => by
      have := mem_range.mp hi
      simp only [g,show n-1-(n-1-i) = i by omega]
  rw [he]
  exact forward_lt fun i hi => hf _ (by omega)

theorem stages_eq (w k n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n*2^k, f i < base w) :
    stages w k n (forward w (n*2^k) f) =
      forward (w*2^k) n (fun i => backward w (2^k) (fun j => f (2^k*i+j))) := by
  induction k generalizing n with
  | zero => simp [stages,backward]
  | succ k ih =>
    let K := 2^k
    have e : n*2^(k+1) = 2*n*K := by unfold K;rw [pow_succ];ring
    have h₁ := ih (2*n) (by rw [e] at hf;exact hf)
    let g := fun i => backward w K (fun j => f (K*i+j))
    have hg (i : Nat) (hi : i < 2*n) : g i < base (w*K) := by
      have hw : base (w*K) = base w^K := by unfold base;rw [pow_mul]
      rw [hw]
      refine backwards_lt fun j hj => hf _ ?_
      rw [e,Nat.mul_comm (2*n)]
      have ht := Nat.mul_le_mul_left K hi
      rw [Nat.mul_succ] at ht
      omega
    rw [stages,e]
    change swap (w*K) n (stages w k (2*n) (forward w (2*n*K) f)) = _
    rw [h₁,swap_eq hg,pow_succ,← Nat.mul_assoc]
    apply forward_congr
    intro i hi
    change g (2*i+1) + g (2*i)*base (w*K) = backward w (K*2) _
    rw [Nat.mul_two,back_add]
    unfold g
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one, Nat.add_assoc, base,pow_mul]
    ring_nf

private theorem backwards_to_front (w n : Nat) (f : Nat → Nat) :
    backward w n f = forward w n (fun i => f (n-1-i)) := by
  unfold backward
  rw [← sum_range_reflect]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    simp only [show n-1-(n-1-i) = i by omega]

theorem even_odd_back {w n : Nat} {f : Nat → Nat} (hf : ∀ i < 2*n, f i < base w) :
    even w n (backward w (2*n) f) = backward (w*2) n (fun i => f (2*i+1)) ∧
    odd w n (backward w (2*n) f) = backward (w*2) n (fun i => f (2*i)) := by
  have he := even_odd (w:=w) (n:=n) (f:=fun i => f (2*n-1-i)) (fun i hi => hf _ (by omega))
  rw [backwards_to_front,he.1,he.2,backwards_to_front,backwards_to_front]
  constructor <;> apply forward_congr <;> intro i hi <;> apply congrArg f <;> omega

def reverse172 (z : Nat) := Nat.shiftRight (stages 80 8 1 z) 6720

theorem reverse172_eq {f : Nat → Nat} (hf : ∀ i < 172, f i < base 80) :
    reverse172 (forward 80 172 f) = backward 80 172 f := by
  let g := fun i => if i < 172 then f i else 0
  have hg (i : Nat) (_h : i < 1*2^8) : g i < base 80 := by
    unfold g
    split
    · exact hf _ (by assumption)
    · decide
  have h := stages_eq 80 8 1 g hg
  have hl : forward 80 (1*2^8) g = forward 80 172 f := by
    change forward 80 (172+84) g = _
    rw [front_add]
    have he : (fun j => g (172+j)) = fun _ => 0 := by
      funext i
      simp [g]
    rw [he,show forward 80 84 (fun _ => 0) = 0 by simp [forward],zero_mul,add_zero]
    exact forward_congr _ _ fun i hi => if_pos hi
  have hu : backward 80 (2^8) g = backward 80 172 f * base 80^84 := by
    change backward 80 (172+84) g = _
    rw [back_add]
    have he : (fun j => g (172+j)) = fun _ => 0 := by
      funext i
      simp [g]
    rw [he,show backward 80 84 (fun _ => 0) = 0 by simp [backward],add_zero]
    have hb : backward 80 172 g = backward 80 172 f :=
      sum_congr rfl fun i hi => by simp [g,mem_range.mp hi]
    rw [hb]
  rw [hl] at h
  have hs : stages 80 8 1 (forward 80 172 f) = backward 80 (2^8) g := by
    rw [h]
    simp [forward]
  change (stages 80 8 1 (forward 80 172 f) >>> (80*84)) = _
  rw [hs,hu,Nat.shiftRight_eq_div_pow,show (2 : Nat) ^ (80*84) = base 80 ^ 84 from pow_mul 2 80 84]
  exact Nat.mul_div_cancel _ (by decide +kernel : 0 < base 80 ^ 84)

end TrackBatch.Reblock
