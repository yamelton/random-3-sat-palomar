module
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
public import TrackBatch.ColumnLines
import all TrackBatch.ColumnLines
public import TrackBatch.ColumnArithmetic
import all TrackBatch.ColumnArithmetic
@[expose] public section


/-! A sequence of biased digits, summarized by its radix encoding,
ordinary sum and the sum of absolute values after removing the bias.
Subdivision into rows of 360 leaves the result unchanged. -/
namespace TrackBatch.Slices
open ThreeSat ThreeSat.Batch ThreeSat.Discount Columns Radix Finset
set_option exponentiation.threshold 1024
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

structure Summary where
  len : Nat
  data : Data
  norm : Nat

def baseSum : Summary := ⟨0,⟨0,0⟩,0⟩

def single (c d : Nat) : Summary := ⟨1,⟨d,d⟩,absDigit c d⟩

def concat (back : Bool) (w : Nat) (x y : Summary) : Summary :=
  ⟨Nat.add x.len y.len, join back w x.len y.len x.data y.data, Nat.add x.norm y.norm⟩

private theorem left_eq (x y : Nat) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
private theorem plus_eq (x y : Nat) : Nat.add x y = x+y := rfl
private theorem times_eq (x y : Nat) : Nat.mul x y = x*y := rfl

theorem concat_nil (back : Bool) (w : Nat) (z : Summary) :
    concat back w baseSum z = z := by
  rcases z with ⟨l,⟨a,b⟩,c⟩
  cases back <;> simp only [concat,baseSum,join,cond_true,cond_false,left_eq,plus_eq,
    times_eq,Nat.zero_add,Nat.zero_mul,Nat.mul_zero,pow_zero,Nat.mul_one]

theorem concat_assoc (back : Bool) (w : Nat) (x y z : Summary) :
    concat back w (concat back w x y) z = concat back w x (concat back w y z) := by
  cases back <;>
    simp only [concat,join,cond_true,cond_false,plus_eq,times_eq,left_eq,
      Nat.add_assoc,mul_add,pow_add] <;>
    congr 2 <;> ring

noncomputable def accumulate {α : Type} (back : Bool) (w : Nat) (f : α → Summary)
    (xs : List α) : Summary :=
  List.rec (motive:=fun _ => Summary) baseSum (fun a _ z => concat back w (f a) z) xs

theorem acc_nil {α : Type} (back : Bool) (w : Nat) (f : α → Summary) :
    accumulate back w f [] = baseSum := rfl

theorem acc_cons {α : Type} (back : Bool) (w : Nat) (f : α → Summary) (x : α) (xs : List α) :
    accumulate back w f (x::xs) = concat back w (f x) (accumulate back w f xs) := rfl

theorem acc_append {α : Type} (back : Bool) (w : Nat) (f : α → Summary) (xs ys : List α) :
    accumulate back w f (xs ++ ys) =
      concat back w (accumulate back w f xs) (accumulate back w f ys) := by
  induction xs with
  | nil => rw [List.nil_append,acc_nil,concat_nil]
  | cons a t ih => rw [List.cons_append,acc_cons,acc_cons,ih,concat_assoc]

theorem acc_flatten {α : Type} (back : Bool) (w : Nat) (f : α → Summary) (xs : List (List α)) :
    accumulate back w (accumulate back w f) xs = accumulate back w f xs.flatten := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [List.flatten_cons,acc_cons,ih,acc_append]

theorem acc_map {α β : Type} (back : Bool) (w : Nat) (f : β → Summary) (g : α → β)
    (xs : List α) :
    accumulate back w (fun x => f (g x)) xs = accumulate back w f (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [List.map_cons,acc_cons,acc_cons,ih]

theorem acc_range (back : Bool) (w c n : Nat) (f : Nat → Nat) :
    accumulate back w (single c) ((List.range n).map f) =
      ⟨n, packed back w n f, ∑ i ∈ range n, absDigit c (f i)⟩ := by
  induction n generalizing f with
  | zero =>
    simp [acc_nil,baseSum,packed,forward,backward]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,acc_cons,ih,
        sum_range_succ']
    have hp : packed back w (n+1) f =
        join back w 1 n ⟨f 0,f 0⟩ (packed back w n (f ∘ Nat.succ)) := by
      conv_lhs => rw [Nat.add_comm,packed_add,packed_one]
      congr 1
      apply packed_ext
      intro i _
      simp [Nat.add_comm]
    rw [hp]
    simp only [concat,single,plus_eq,Nat.add_comm 1,Function.comp_apply,Nat.succ_eq_add_one]
    rw [Nat.add_comm (absDigit c (f 0))]

theorem acc_list {α : Type} (back : Bool) (w c : Nat) (f : α → Nat) (xs : List α)
    (v : Nat → α) (n : Nat) (h : xs = (List.range n).map v) :
    accumulate back w (fun a => single c (f a)) xs =
      ⟨n,packed back w n (f ∘ v),∑ i ∈ range n, absDigit c (f (v i))⟩ := by
  rw [h,acc_map,List.map_map,acc_range]
  rfl

theorem list_range {α : Type} (xs : List α) (a : α) (n : Nat) (h : xs.length = n) :
    xs = (List.range n).map (fun i => xs[i]?.getD a) := by
  apply List.ext_getElem
  · simp [h]
  intro i hi hx
  rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi]
  rfl

end TrackBatch.Slices
