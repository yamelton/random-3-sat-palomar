module
public import TrackBatch.FormsBase
import all TrackBatch.FormsBase
public import TrackBatch.WideNorm
import all TrackBatch.WideNorm
@[expose] public section


/-! A whole 10 × 182 sheet occupies 80-bit lanes. Scalar multiplication by
a price updates every lane at once. The common offset is removed using the
exact sum of prices, which itself fits in one 32-bit lane. -/
namespace TrackBatch.Forms
open ThreeSat Packet Radar Cascade TrackPower Radix Lanes Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def bias : Nat := 4398046511104
def bound : Nat := 8796093022208
def maxCell : Nat := bound * 65536 * 10000

abbrev Cell := Nat × Nat
abbrev Parts := List (List Cell)

def priceAt (p i : Nat) := Dense.digit 32 p i

def extend (p : Nat) (x : Cell) :=
  Nat.mul (priceAt p x.1) x.2

noncomputable def accumulate {α : Type} (f : α → Nat) (xs : List α) :=
  List.rec (motive:= fun _ => Nat) 0 (fun x _ y => Nat.add (f x) y) xs

noncomputable def fullWord (p : Nat) (xs : Parts) :=
  accumulate (accumulate (extend p)) xs

theorem append {α : Type} (f : α → Nat) (xs ys : List α) :
    accumulate f (xs++ys) = accumulate f xs + accumulate f ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a xs ih =>
    change f a + accumulate f (xs++ys) = f a + accumulate f xs + accumulate f ys
    rw [ih,Nat.add_assoc]

theorem flatten {α : Type} (f : α → Nat) (xs : List (List α)) :
    accumulate (accumulate f) xs = accumulate f xs.flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change accumulate f a + accumulate (accumulate f) xs = _
    rw [ih,List.flatten_cons,append]

theorem acc_range {α : Type} (f : α → Nat) (g : Nat → α) (n : Nat) :
    accumulate f ((List.range n).map g) = ∑ i ∈ range n, f (g i) := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [List.range_succ,List.map_append,append,ih,sum_range_succ]
    rfl

def projected (x : Nat → Nat → Nat) (s p j : Nat) :=
  ∑ l ∈ range s, priceAt p l * x l j

def weightedOffset (p : Nat) := Nat.mul bias (Wide.mass 32 p)

def priceFits (s p : Nat) :=
  Nat.ble p (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 s)) 1)

structure Prices (s p : Nat) (q : Linear.Big) : Prop where
  length : s ≤ 10000
  fits : priceFits s p = true
  check : ∀ i < s, Linear.val q i = (priceAt p i:Int) ∧ priceAt p i ≤ 65536

structure Packed (B : Chart) (v : Linear.Big) (s : Nat) (xs : Parts)
    (x : Nat → Nat → Nat) : Prop where
  desc : xs.flatten = (List.range s).map (fun l => (l,forward 80 1820 (x l)))
  size : ∀ l < s, ∀ j < 1820, x l j ≤ bound
  value : ∀ l < s, ∀ i < 10, ∀ j < 182,
    (x l (182*i+j):Int) = pairColumn B v i j l + bias

variable {B : Chart} {v q : Linear.Big} {s p : Nat} {xs : Parts}
  {x : Nat → Nat → Nat}

theorem Packed.full (h : Packed B v s xs x) (p : Nat) :
    fullWord p xs = forward 80 1820 (projected x s p) := by
  rw [fullWord,flatten,h.desc,acc_range]
  change (∑ i ∈ range s, priceAt p i * forward 80 1820 (x i)) = _
  unfold forward projected
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem Prices.mass (h : Prices s p q) :
    Wide.mass 32 p = ∑ i ∈ range s, priceAt p i := by
  have hp := h.fits
  change Nat.ble p ((1 <<< (32*s))-1) = true at hp
  rw [Nat.ble_eq,Nat.shiftLeft_eq,one_mul,pow_mul] at hp
  have hb : p < base 32 ^ s := by
    have hu : (0:Nat) < (2^32)^s := by positivity
    unfold base
    omega
  have he : p = forward 32 s (priceAt p) := rebuild hb
  conv_lhs => rw [he]
  apply Wide.mass_eq (by decide)
  calc
    _ ≤ ∑ _i ∈ range s, 65536 := sum_le_sum fun i hi => (h.check i (mem_range.mp hi)).2
    _ = s*65536 := by simp
    _ ≤ 10000*65536 := Nat.mul_le_mul_right _ h.length
    _ < _ := by decide

theorem projected_bound (hx : Packed B v s xs x) (hp : Prices s p q)
    (j : Nat) (hj : j < 1820) : projected x s p j ≤ maxCell := by
  calc
    _ ≤ ∑ _i ∈ range s, 65536 * bound := sum_le_sum fun i hi =>
      Nat.mul_le_mul (hp.check i (mem_range.mp hi)).2 (hx.size i (mem_range.mp hi) j hj)
    _ = s*(65536*bound) := by simp
    _ ≤ 10000*(65536*bound) := Nat.mul_le_mul_right _ hp.length
    _ = _ := by decide

theorem extract (hx : Packed B v s xs x) (hp : Prices s p q)
    (j : Nat) (hj : j < 1820) :
    lane 80 (fullWord p xs) j = projected x s p j := by
  rw [hx.full]
  exact lane_forward (fun i hi => lt_of_le_of_lt (projected_bound hx hp i hi)
    (by decide +kernel : maxCell < base 80)) _ hj

theorem get_arr {α : Type} [Inhabited α] (f : Nat → α) {i n : Nat} (hi : i < n) :
    Radar.get (Radar.arr n f) i = f i := by
  simp [Radar.get,Radar.arr,Array.getD,hi]

theorem exact_mixed (B : Chart) (v q : Linear.Big) (s : Nat)
    {i j : Nat} (hi : i < 10) (hj : j < 182) :
    item (mixed (sheets B s 91 v) 91 q) i j =
      2 * ∑ l ∈ range s, pairColumn B v i j l * Linear.val q l := by
  rw [item,mixed,get_arr _ (show i < small from hi),
    Linear.val_tab _ (show j < small+more 91 from hj),sheets,
    get_arr _ (show i < small from hi),get_arr _ (show j < small+more 91 from hj),Linear.dot_eq]
  exact congrArg (fun z : Int => 2*z) (sum_congr rfl fun l hl => by
    rw [Linear.row_val _ (mem_range.mp hl)]; rfl)

theorem mixed_eq (hx : Packed B v s xs x) (hp : Prices s p q)
    {i j : Nat} (hi : i < 10) (hj : j < 182) :
    item (mixed (sheets B s 91 v) 91 q) i j =
      2*((lane 80 (fullWord p xs) (182*i+j):Int) - weightedOffset p) := by
  rw [exact_mixed _ _ _ _ hi hj,extract hx hp _ (by omega)]
  apply congrArg (fun z : Int => 2*z)
  change _ = (projected x s p (182*i+j):Int) - ((bias*Wide.mass 32 p : Nat):Int)
  rw [projected,hp.mass,Int.natCast_mul]
  push_cast
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun l hl => by
    have h := mem_range.mp hl
    rw [(hp.check l h).1,hx.value l h _ hi _ hj]
    ring

#print axioms TrackBatch.Forms.mixed_eq
end TrackBatch.Forms
