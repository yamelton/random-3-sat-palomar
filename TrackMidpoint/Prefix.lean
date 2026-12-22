module
public import TrackMidpoint.Columns
import all TrackMidpoint.Columns
public import SatRoll
import all SatRoll
@[expose] public section


/-! A prefix of a packed column is obtained by masking the low digits and
shifting the reversed digits. Reduction modulo 2^128−1 recovers the exact
sum because the number of bounded entries is at most 11200. -/
namespace TrackMidpoint.Cols
open ThreeSat ThreeSat.Radar TrackBatch Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem upper {n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i ≤ 2^48) :
    Radix.forward 128 n f < (2^128)^n ∧ Radix.backward 128 n f < (2^128)^n := by
  induction n generalizing f with
  | zero => simp [Radix.forward,Radix.backward]
  | succ n ih =>
    rw [pow_succ (2^128:Nat) n,forward_cons]
    have hr := Radix.packed_add true 128 n 1 f
    rw [Radix.packed_one] at hr
    have hr' := congrArg Radix.Data.word hr
    change Radix.backward 128 (n+1) f = (Radix.backward 128 n f <<< 128) + f (n+0) at hr'
    rw [hr',Nat.shiftLeft_eq,Nat.add_zero]
    have small (i : Nat) (hi : i < n+1) : f i < 2^128 :=
      lt_of_le_of_lt (hf i hi) (by decide)
    constructor
    · have h := (ih (f:=fun i => f (1+i)) fun i hi => hf (1+i) (by omega)).1
      have hh := Nat.mul_le_mul_right (2^128) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hh
      rw [Nat.add_comm]
      exact lt_of_lt_of_le (Nat.add_lt_add_left (small 0 (Nat.zero_lt_succ _)) _) hh
    · have h := (ih (f:=f) fun i hi => hf i (by omega)).2
      have hh := Nat.mul_le_mul_right (2^128) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hh
      exact lt_of_lt_of_le (Nat.add_lt_add_left (small n (Nat.lt_succ_self _)) _) hh

theorem mod_sum (n : Nat) (f : Nat → Nat) :
    Radix.forward 128 n f % (2^128-1) = (∑ i ∈ range n, f i) % (2^128-1) := by
  induction n generalizing f with
  | zero => simp [Radix.forward]
  | succ n ih =>
    have he := Radix.packed_add false 128 1 n f
    rw [Radix.packed_one,Nat.add_comm 1 n] at he
    have he' := congrArg Radix.Data.total he
    change ∑ i ∈ range (n+1), f i = f 0 + ∑ i ∈ range n, f (1+i) at he'
    rw [he',forward_cons,Nat.add_mod,Nat.mul_mod,ih,
      show 2^128 % (2^128-1) = 1 by decide,Nat.mul_one,Nat.mod_mod]
    exact (Nat.add_mod _ _ _).symm

theorem exact_sum {n : Nat} {f : Nat → Nat}
    (hn : n ≤ 11200) (hf : ∀ i < n, f i ≤ 2^48) :
    Radix.forward 128 n f % (2^128-1) = ∑ i ∈ range n, f i := by
  rw [mod_sum]
  apply Nat.mod_eq_of_lt
  calc
    _ ≤ ∑ _ ∈ range n, 2^48 := sum_le_sum fun i hi => hf i (mem_range.mp hi)
    _ = n*2^48 := by simp
    _ ≤ 11200*2^48 := Nat.mul_le_mul_right _ hn
    _ < 2^128-1 := by decide

def Column.take (z : Column) (m : Nat) : Column :=
  let bits := Nat.mul 128 m
  let word := Nat.land z.word (Nat.sub (Nat.shiftLeft 1 bits) 1)
  ⟨bits,word,Nat.shiftRight z.rev (Nat.sub z.bits bits),
    Nat.mod word 340282366920938463463374607431768211455⟩

theorem take_encode {m k : Nat} {f : Nat → Nat}
    (hu : m ≤ 11200) (hf : ∀ i < m+k, f i ≤ 2^48) :
    (encode (m+k) f).take m = encode m f := by
  have hlo := (upper (f:=f) (n:=m) (fun i hi => hf i (by omega))).1
  have hhi := (upper (f:=fun i => f (m+i)) (n:=k) (fun i hi => hf (m+i) (by omega))).2
  rw [encode_add]
  let g := fun i => f (m+i)
  have he : ((Radix.forward 128 m f + (Radix.forward 128 k g <<< (128*m))) &&&
      ((1 <<< (128*m))-1)) = Radix.forward 128 m f := by
    rw [Nat.shiftLeft_eq 1 (128*m),Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,pow_mul,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hlo]
  have hr : (((Radix.backward 128 m f <<< (128*k)) + Radix.backward 128 k g) >>>
      ((128*m+128*k)-128*m)) = Radix.backward 128 m f := by
    rw [Nat.add_sub_cancel_left,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_mul,Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hhi,Nat.zero_add]
  have hs := exact_sum (f:=f) hu (fun i hi => hf i (by omega))
  let v := (Radix.forward 128 m f + (Radix.forward 128 k g <<< (128*m))) &&&
      ((1 <<< (128*m))-1)
  change Column.mk (128*m) v
    (((Radix.backward 128 m f <<< (128*k)) + Radix.backward 128 k g) >>>
      ((128*m+128*k)-128*m)) (v % (2^128-1)) = _
  unfold v
  rw [he,hr,hs]
  rfl

theorem Column.Valid.take {z : Column} {n : Nat} {x : Nat → Int} (h : z.Valid n x)
    {m : Nat} (hm : m ≤ n) (hu : m ≤ 11200) : (z.take m).Valid m x := by
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨f,?_,fun i hi => hf i (lt_of_lt_of_le hi hm)⟩
  have hh : m + (n-m) = n := Nat.add_sub_of_le hm
  rw [← hh]
  exact take_encode hu (fun i hi => (hf i (hh ▸ hi)).1)

theorem Correct.prefix {n : Nat} {A : Chart} {M : Nat → Pair} (h : Correct n A M)
    {m : Nat} (hm : m ≤ A.size) (hu : m ≤ 11200) {j : Nat} (hj : j < n)
    (b back : Bool) :
    Radix.Represents back 128 m (2^47) (2^48) ((((M j).get b).take m).data back)
      (Linear.val (Roll.col A m j b)) :=
  ((h j hj b).take hm hu).tab back

#print axioms Correct.prefix
end TrackMidpoint.Cols
