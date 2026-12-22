module
public import ThreeSat.Linear.Split
import all ThreeSat.Linear.Split
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section


/-! Exact inner products by coefficient extraction. A radix much larger
than the product bound prevents carries from low-order coefficients.
The theorem also applies to rows with a bias used for signed entries. -/
namespace TrackBatch.Radix
open Finset

def base (w : Nat) := 2 ^ w

def forward (w n : Nat) (f : Nat → Nat) :=
  ∑ i ∈ range n, f i * base w ^ i

def backward (w n : Nat) (f : Nat → Nat) :=
  ∑ i ∈ range n, f i * base w ^ (n-1-i)

def raw (w n x y : Nat) :=
  Nat.land (Nat.shiftRight (Nat.mul x y) (Nat.mul w (Nat.sub n 1))) (Nat.sub (Nat.pow 2 w) 1)

private theorem extract {b n lo target hi : Nat} (hb : 0 < b)
    (hl : lo < b^(n-1)) (ht : target < b) :
    (lo + target*b^(n-1) + hi*b*b^(n-1)) / b^(n-1) % b = target := by
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.add_mul_div_right _ _ (Nat.pow_pos hb),
      Nat.div_eq_of_lt hl, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

theorem raw_eq {w n A B : Nat} {f g : Nat → Nat}
    (hn : 0 < n) (hw : n*n*(A*B) < base w)
    (hf : ∀ i < n, f i ≤ A) (hg : ∀ i < n, g i ≤ B) :
    raw w n (forward w n f) (backward w n g) = ∑ i ∈ range n, f i * g i := by
  let b := base w
  have hb : 0 < b := Nat.pow_pos (by decide)
  let upper := fun i j => if j < i then f i * g j * b ^ (i-1-j) else 0
  let lower := fun i j => if i < j then f i * g j * b ^ (i + (n-1-j)) else 0
  let lo := ∑ i ∈ range n, ∑ j ∈ range n, lower i j
  let hi := ∑ i ∈ range n, ∑ j ∈ range n, upper i j
  let target := ∑ i ∈ range n, f i * g i
  have factor : forward w n f * backward w n g =
      lo + target*b^(n-1) + hi*b*b^(n-1) := by
    have diag : target = ∑ i ∈ range n, ∑ j ∈ range n,
        if i = j then f i * g j else 0 := by
      exact sum_congr rfl fun i h => by simp [h]
    rw [diag]
    unfold forward backward lo hi
    rw [sum_mul_sum]
    simp only [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi' => sum_congr rfl fun j hj' => ?_
    have hj := mem_range.mp hj'
    unfold lower upper
    change f i * b ^ i * (g j * b ^ (n-1-j)) = _
    rw [mul_mul_mul_comm, ← pow_add]
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · simp [hij, Nat.ne_of_lt hij, Nat.not_lt_of_ge (Nat.le_of_lt hij)]
    · subst j
      rw [show i + (n-1-i) = n-1 by omega]
      simp
    · rw [show i + (n-1-j) = (i-1-j) + 1 + (n-1) by omega, pow_add, pow_succ]
      simp [hij, (Nat.ne_of_lt hij).symm, Nat.not_lt_of_ge (Nat.le_of_lt hij), mul_assoc]
  have small : lo < b^(n-1) := by
    by_cases h : n = 1
    · subst n
      simp [lo, lower]
    have bound (i j : Nat) (hi' : i ∈ range n) (hj' : j ∈ range n) :
        lower i j ≤ A*B*b^(n-2) := by
      have hj := mem_range.mp hj'
      unfold lower
      split
      · exact Nat.mul_le_mul (Nat.mul_le_mul (hf i (mem_range.mp hi')) (hg j hj))
          (Nat.pow_le_pow_right hb (by omega))
      · exact Nat.zero_le _
    calc
      lo ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, A*B*b^(n-2) :=
        sum_le_sum fun i hi' => sum_le_sum fun j hj' => bound _ _ hi' hj'
      _ = n*n*(A*B)*b^(n-2) := by simp [mul_assoc]
      _ < b*b^(n-2) := Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos hb)
      _ = b^(n-1) := by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have htarget : target < b := by
    calc
      target ≤ ∑ _i ∈ range n, A*B := sum_le_sum fun i hi' =>
        Nat.mul_le_mul (hf i (mem_range.mp hi')) (hg i (mem_range.mp hi'))
      _ = n*(A*B) := by simp
      _ ≤ n*n*(A*B) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n hn)
      _ < b := hw
  change ((forward w n f * backward w n g) >>> (w*(n-1))) &&& (2^w-1) = _
  rw [factor, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  exact extract hb small htarget

end TrackBatch.Radix

namespace TrackBatch.Radix
open Finset

/-- Two nonnegative integers per signed vector. The first is a packed
integer, the second is the sum of its biased digits. -/
structure Data where
  word : Nat
  total : Nat

def packed (back : Bool) (w n : Nat) (f : Nat → Nat) : Data :=
  ⟨if back then backward w n f else forward w n f, ∑ i ∈ range n, f i⟩

def Represents (back : Bool) (w n c cap : Nat) (z : Data) (x : Nat → Int) : Prop :=
  ∃ f : Nat → Nat, z = packed back w n f ∧
    ∀ i < n, f i ≤ cap ∧ (f i : Int) = x i + c

def pos (w n c d : Nat) (x y : Data) :=
  Nat.add (raw w n x.word y.word) (Nat.mul n (Nat.mul c d))

def neg (c d : Nat) (x y : Data) := Nat.add (Nat.mul c y.total) (Nat.mul d x.total)

def inner (w n c d : Nat) (x y : Data) :=
  (pos w n c d x y : Int) - neg c d x y

theorem inner_eq {w n c d A B : Nat} {x y : Data} {f g : Nat → Int}
    (hn : 0 < n) (hw : n*n*(A*B) < base w)
    (hx : Represents false w n c A x f) (hy : Represents true w n d B y g) :
    inner w n c d x y = ∑ i ∈ range n, f i * g i := by
  obtain ⟨p, rfl, hp⟩ := hx
  obtain ⟨q, rfl, hq⟩ := hy
  change (((raw w n (forward w n p) (backward w n q) + n*(c*d) : Nat) : Int)
    - ((c*(∑ i ∈ range n, q i) + d*(∑ i ∈ range n, p i) : Nat) : Int)) = _
  rw [raw_eq hn hw (fun i hi => (hp i hi).1) (fun i hi => (hq i hi).1)]
  push_cast
  rw [show (n:Int)*((c:Int)*d) = ∑ _i ∈ range n, (c:Int)*d by simp, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [(hp i (mem_range.mp hi)).2, (hq i (mem_range.mp hi)).2]
  ring

theorem inner_dot {w n c d A B : Nat} {x y : Data} {u v : ThreeSat.Linear.Pack n}
    (hn : 0 < n) (hw : n*n*(A*B) < base w)
    (hx : Represents false w n c A x (ThreeSat.Linear.val u.data))
    (hy : Represents true w n d B y (ThreeSat.Linear.val v.data)) :
    inner w n c d x y = ThreeSat.Linear.dot u v := by
  rw [ThreeSat.Linear.dot_eq]
  exact inner_eq hn hw hx hy

theorem inner_exact {w n c d A B : Nat} {x y : Data} {u v : ThreeSat.Linear.Big}
    (t : Int) (hn : 0 < n) (hw : n*n*(A*B) < base w)
    (hx : Represents false w n c A x (ThreeSat.Linear.val u))
    (hy : Represents true w n d B y (ThreeSat.Linear.val v)) :
    inner w n c d x y =
      ThreeSat.Linear.exactDot t (ThreeSat.Linear.split n t u) (ThreeSat.Linear.split n t v) := by
  rw [ThreeSat.Linear.exactDot_eq]
  exact inner_eq hn hw hx hy

end TrackBatch.Radix
