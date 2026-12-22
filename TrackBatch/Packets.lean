module
public import TrackBatch.WideSlots
import all TrackBatch.WideSlots
@[expose] public section


/-! Four consecutive rows can be packed in one 576-bit lane.
This lets the second pass read four coefficients at a time. -/
namespace TrackBatch.Packets
open Radix Slices Lanes
set_option maxHeartbeats 150000

structure Pack where
  len : Nat
  word : Nat

def unit (z : Nat) : Pack := ⟨1,z⟩

def cat (back : Bool) (w : Nat) (x y : Pack) : Pack :=
  ⟨Nat.add x.len y.len,
    bif back then Nat.add (Nat.shiftLeft x.word (Nat.mul w y.len)) y.word
             else Nat.add x.word (Nat.shiftLeft y.word (Nat.mul w x.len))⟩

noncomputable def stream {α : Type} (back : Bool) (w : Nat) (f : α → Pack)
    (xs : List α) : Pack :=
  List.rec (motive:=fun _ => Pack) ⟨0,0⟩ (fun a _ z => cat back w (f a) z) xs

theorem nil {α : Type} (back : Bool) (w : Nat) (f : α → Pack) :
    stream back w f [] = ⟨0,0⟩ := rfl

theorem cons {α : Type} (back : Bool) (w : Nat) (f : α → Pack) (x : α) (xs : List α) :
    stream back w f (x::xs) = cat back w (f x) (stream back w f xs) := rfl

def keep (s : Summary) : Pack := ⟨s.len,s.data.word⟩
def lift (p : Pack) : Summary := ⟨p.len,⟨p.word,0⟩,0⟩

theorem cat_eq (back : Bool) (w : Nat) (x y : Summary) :
    cat back w (keep x) (keep y) = keep (concat back w x y) := rfl

theorem cat_nil (back : Bool) (w : Nat) (y : Pack) : cat back w ⟨0,0⟩ y = y :=
  congrArg keep (concat_nil back w (lift y))

theorem assoc (back : Bool) (w : Nat) (x y z : Pack) :
    cat back w (cat back w x y) z = cat back w x (cat back w y z) :=
  congrArg keep (concat_assoc back w (lift x) (lift y) (lift z))

theorem append {α : Type} (back : Bool) (w : Nat) (f : α → Pack) (xs ys : List α) :
    stream back w f (xs++ys) = cat back w (stream back w f xs) (stream back w f ys) := by
  induction xs with
  | nil => rw [List.nil_append,nil,cat_nil]
  | cons x xs ih => rw [List.cons_append,cons,cons,ih,assoc]

theorem flatten {α : Type} (back : Bool) (w : Nat) (f : α → Pack) (xs : List (List α)) :
    stream back w (stream back w f) xs = stream back w f xs.flatten := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [List.flatten_cons,cons,ih,append]

theorem equal {α β : Type} (back : Bool) (w : Nat) {f : α → Pack} {g : β → Pack}
    {xs : List α} {ys : List β} (h : List.Forall₂ (fun x y => f x = g y) xs ys) :
    stream back w f xs = stream back w g ys := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [cons,cons,hx,ih]

theorem stream_acc {α : Type} (back : Bool) (w : Nat) (f : α → Nat) (xs : List α) :
    stream back w (fun x => unit (f x)) xs =
      keep (accumulate back w (fun x => single 0 (f x)) xs) := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [cons,acc_cons,ih];rfl

theorem at_list {α : Type} (back : Bool) (w : Nat) (f : α → Nat) (xs : List α)
    (g : Nat → α) (n : Nat) (h : xs = (List.range n).map g) :
    stream back w (fun x => unit (f x)) xs =
      ⟨n,(packed back w n (f ∘ g)).word⟩ := by
  rw [stream_acc,acc_list _ _ _ _ _ g n h];rfl

theorem length {α : Type} (back : Bool) (w : Nat) (f : α → Nat) (xs : List α) :
    (stream back w (fun x => unit (f x)) xs).len = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons,List.length_cons]
    change 1 + (stream back w (fun x => unit (f x)) xs).len = _
    rw [ih,Nat.add_comm]

private theorem unit_len (x : Nat) : (unit x).len = 1 := rfl
private theorem unit_word (x : Nat) : (unit x).word = x := rfl
private theorem left_eq (x y : Nat) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
private theorem plus_eq (x y : Nat) : Nat.add x y = x+y := rfl
private theorem times_eq (x y : Nat) : Nat.mul x y = x*y := rfl

theorem word_bound {α : Type} (back : Bool) (w : Nat) {f : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, f x < base w) :
    (stream back w (fun x => unit (f x)) xs).word < (base w)^xs.length := by
  induction xs with
  | nil => simp [nil]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [cons,List.length_cons]
    cases back <;> simp only [cat,unit_len,unit_word,cond_true,cond_false,plus_eq,times_eq,left_eq,length,
      Nat.mul_one,pow_mul]
    · rw [pow_succ]
      exact lt_of_lt_of_le (Nat.add_lt_add_right hx _)
        (by unfold base; rw [add_comm,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht)
    · rw [pow_succ']
      exact lt_of_lt_of_le (Nat.add_lt_add_left ht _)
        (by unfold base; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx)

theorem word_forward {α : Type} (back : Bool) (w W k : Nat) (f : α → Nat → Nat)
    (xs : List α) :
    (stream back w (fun x => unit (forward W k (f x))) xs).word =
      forward W k (fun i => (stream back w (fun x => unit (f x i)) xs).word) := by
  induction xs with
  | nil => simp [nil,forward]
  | cons x xs ih =>
    rw [cons]
    cases back <;> simp only [cat,unit_len,unit_word,cond_true,cond_false,plus_eq,times_eq,left_eq,length,
      Nat.mul_one,cons] at ih ⊢
    · rw [ih,mul_comm _ (2^w), Lanes.mul, Lanes.add]
      exact forward_congr _ _ fun i _ => by simp [Nat.mul_comm]
    · rw [ih,mul_comm _ (2^(w*xs.length)),Lanes.mul,Lanes.add]
      exact forward_congr _ _ fun i _ => by simp [Nat.mul_comm]

theorem project {α : Type} (back : Bool) {w W k : Nat}
    (f : α → Nat → Nat) (xs : List α) (hw : w*xs.length ≤ W)
    (hf : ∀ x ∈ xs, ∀ i < k, f x i < base w) (i : Nat) (hi : i < k) :
    lane W (stream back w (fun x => unit (forward W k (f x))) xs).word i =
      (stream back w (fun x => unit (f x i)) xs).word := by
  rw [word_forward]
  apply lane_forward _ i hi
  intro j hj
  refine lt_of_lt_of_le (word_bound back w (f:=fun x => f x j)
    (fun x hx => hf x hx j hj)) ?_
  unfold base
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hw

end TrackBatch.Packets
