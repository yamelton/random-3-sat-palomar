module
public import TrackMidpoint.Vector
import all TrackMidpoint.Vector
@[expose] public section


/-! Exact transpose of the published beams. A column carries its digits in
both orders and the sum of those digits. This permits later inner products
to be checked by one multiplication and correction for the signed bias. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Radar TrackBatch

namespace Cols
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Column where
  bits : Nat
  word : Nat
  rev : Nat
  total : Nat
  deriving Inhabited

structure Pair where
  re : Column
  im : Column
  deriving Inhabited

def Pair.get (p : Pair) (b : Bool) := bif b then p.im else p.re

def Column.data (z : Column) (back : Bool) : Radix.Data :=
  ⟨bif back then z.rev else z.word, z.total⟩

def encode (n : Nat) (f : Nat → Nat) : Column :=
  ⟨128*n,Radix.forward 128 n f,Radix.backward 128 n f,∑ i ∈ range n, f i⟩

def Column.Valid (z : Column) (n : Nat) (x : Nat → Int) : Prop :=
  ∃ f : Nat → Nat, z = encode n f ∧ ∀ i < n, f i ≤ 2^48 ∧ (f i:Int) = x i + 2^47

theorem Column.Valid.rep {z : Column} {n : Nat} {x : Nat → Int} (h : z.Valid n x)
    (back : Bool) :
    Radix.Represents back 128 n (2^47) (2^48) (z.data back) x := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f,by cases back <;> rfl, hf⟩

theorem Column.Valid.tab {z : Column} {n : Nat} {x : Nat → Int} (h : z.Valid n x)
    (back : Bool) :
    Radix.Represents back 128 n (2^47) (2^48) (z.data back) (Linear.val (Linear.tab n x)) := by
  obtain ⟨f,hp,hf⟩ := h.rep back
  exact ⟨f,hp,fun i hi => by rw [Linear.val_tab x hi]; exact hf i hi⟩

def join (x y : Column) : Column :=
  ⟨Nat.add x.bits y.bits,
    Nat.add x.word (Nat.shiftLeft y.word x.bits),
    Nat.add (Nat.shiftLeft x.rev y.bits) y.rev, Nat.add x.total y.total⟩

theorem encode_add (n m : Nat) (f : Nat → Nat) :
    encode (n+m) f = join (encode n f) (encode m (fun i => f (n+i))) := by
  have he := Radix.packed_add false 128 n m f
  have hr := Radix.packed_add true 128 n m f
  unfold encode join
  congr 1
  · exact Nat.mul_add _ _ _
  · exact congrArg Radix.Data.word he
  · exact congrArg Radix.Data.word hr
  · exact congrArg Radix.Data.total he

theorem encode_ext (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    encode n f = encode n g := by
  have he := Radix.packed_ext false 128 n h
  have hr := Radix.packed_ext true 128 n h
  unfold encode
  congr 1
  · exact congrArg Radix.Data.word he
  · exact congrArg Radix.Data.word hr
  · exact congrArg Radix.Data.total he

def digit (z j : Nat) :=
  Nat.land (Nat.shiftRight z (Nat.mul 128 j)) 340282366920938463463374607431768211455

theorem digit_eq (z j : Nat) :
    digit z j = z / (2^128)^j % 2^128 := by
  change ((z >>> (128*j)) &&& (2^128-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

theorem forward_cons (n : Nat) (f : Nat → Nat) :
    Radix.forward 128 (n+1) f =
      f 0 + Radix.forward 128 n (fun i => f (1+i)) * 2^128 := by
  have he := Radix.packed_add false 128 1 n f
  rw [Radix.packed_one,Nat.add_comm 1 n] at he
  have he' := congrArg Radix.Data.word he
  change Radix.forward 128 (n+1) f = f 0 + (Radix.forward 128 n (fun i => f (1+i)) <<< 128) at he'
  rw [Nat.shiftLeft_eq] at he'
  exact he'

theorem extract {n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i ≤ 2^48)
    (j : Nat) (hj : j < n) :
    digit (Radix.forward 128 n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h : f 0 < 2^128 := lt_of_le_of_lt (hf 0 (Nat.zero_lt_succ _)) (by decide)
    rw [forward_cons]
    cases j with
    | zero =>
      rw [digit_eq,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
    | succ j =>
      rw [digit_eq,pow_succ' (2^128:Nat) j,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add,← digit_eq]
      rw [ih (fun i hi => hf (1+i) (by omega)) j (by omega),Nat.add_comm 1 j]

def read (b : Bool) (j : Nat) (p : PackedBeam) :=
  digit (bif b then p.im.word else p.re.word) j

theorem read_ok {n : Nat} {p : Beam} {q : PackedBeam} (h : Agreement n p q)
    (b : Bool) {j : Nat} (hj : j < n) :
    read b j q ≤ 2^48 ∧ (read b j q:Int) = Linear.val (coord p b) j + 2^47 := by
  have he : Radix.Represents false 128 n (2^47) (2^48) (bif b then q.im else q.re)
      (Linear.val (coord p b)) := by cases b; exact h.re; exact h.im
  obtain ⟨f,hp,hf⟩ := he
  have hr : read b j q = digit (bif b then q.im else q.re).word j := by cases b <;> rfl
  rw [hr,hp]
  change digit (Radix.forward 128 n f) j ≤ 2^48 ∧
    (digit (Radix.forward 128 n f) j:Int) = _
  rw [extract (fun i hi => (hf i hi).1) j hj]
  exact hf j hj

def nil : Column := ⟨0,0,0,0⟩

noncomputable def piece (b : Bool) (j : Nat) : List PackedBeam → Column :=
  List.rec (motive := fun _ => Column) nil (fun p _ ih =>
    let x := read b j p
    join ⟨128,x,x,x⟩ ih)

noncomputable def blocks (b : Bool) (j : Nat) : List (List PackedBeam) → Column :=
  List.rec (motive := fun _ => Column) nil (fun xs _ ih => join (piece b j xs) ih)

def digits (b : Bool) (j : Nat) (xs : List PackedBeam) (i : Nat) : Nat :=
  (xs[i]?.map (read b j)).getD 0

theorem digits_get (b : Bool) (j : Nat) {xs : List PackedBeam} {i : Nat} (hi : i < xs.length) :
    digits b j xs i = read b j xs[i] := by simp [digits,hi]

theorem piece_eq (b : Bool) (j : Nat) (xs : List PackedBeam) :
    piece b j xs = encode xs.length (digits b j xs) := by
  induction xs with
  | nil => simp [encode,Radix.forward,Radix.backward]; rfl
  | cons p xs ih =>
    change join ⟨128,read b j p,read b j p,read b j p⟩ (piece b j xs) = _
    rw [List.length_cons,Nat.add_comm,encode_add]
    have he : (fun i => digits b j (p::xs) (1+i)) = digits b j xs := by
      funext i
      simp [digits,Nat.add_comm]
    rw [he,← ih]
    simp [encode,Radix.forward,Radix.backward,digits]

theorem encode_append (b : Bool) (j : Nat) (xs ys : List PackedBeam) :
    encode (xs++ys).length (digits b j (xs++ys)) =
      join (encode xs.length (digits b j xs)) (encode ys.length (digits b j ys)) := by
  rw [List.length_append,encode_add]
  congr 1
  · exact encode_ext _ fun i hi => by simp [digits,List.getElem?_append_left hi]
  · exact encode_ext _ fun i hi => by
      simp [digits,List.getElem?_append_right (Nat.le_add_right xs.length i)]

theorem blocks_eq (b : Bool) (j : Nat) (xs : List (List PackedBeam)) :
    blocks b j xs = encode xs.flatten.length (digits b j xs.flatten) := by
  induction xs with
  | nil => simp [encode,Radix.forward,Radix.backward]; rfl
  | cons x xs ih =>
    change join (piece b j x) (blocks b j xs) = _
    rw [List.flatten_cons,encode_append,ih,piece_eq]

noncomputable def agrees (xs : List (List PackedBeam)) (j : Nat) (v : Pair) : Prop :=
  v = ⟨blocks false j xs,blocks true j xs⟩

def Correct (n : Nat) (A : Chart) (M : Nat → Pair) : Prop :=
  ∀ j < n, ∀ b, ((M j).get b).Valid A.size
    (fun i => Linear.val (coord (beam A i) b) j)

theorem correct {n : Nat} {A : Chart} {xs : List (List PackedBeam)} {M : Nat → Pair}
    (h : Representation n A xs.flatten) (hm : ∀ j < n, agrees xs j (M j)) :
    Correct n A M := by
  intro j hj b
  have he : (M j).get b = blocks b j xs := by
    have := hm j hj
    rw [agrees] at this
    rw [this]
    cases b <;> rfl
  rw [he,blocks_eq,h.size]
  refine ⟨_,rfl,?_⟩
  intro i hi
  rw [digits_get b j hi]
  exact read_ok (h.get i hi) b hj

#print axioms correct
end Cols
end TrackMidpoint
