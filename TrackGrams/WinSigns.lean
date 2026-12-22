module
public import TrackBatch.SlimDot
import all TrackBatch.SlimDot
public import TrackGrams.WinMask
import all TrackGrams.WinMask
public import TrackPower.Window
import all TrackPower.Window
@[expose] public section


/-! Exact signed dot product of two spectral columns, with a price
multiplying the first factor. The coefficient of the convolution at
the matching power recovers all terms in the dot product. -/
namespace TrackHigh
open ThreeSat Packet Radar Cascade TrackBatch TrackPower
open TrackPower.Window (GridOK Mat)
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open Finset TrackMidpoint Radix Linear

def colIndex (i : ℕ) := Nat.div (Nat.add 10 i) 2
def imaginary (i : ℕ) := !(Nat.beq (Nat.mod (Nat.add 10 i) 2) 0)
def flipSign (i : ℕ) (x : ℤ) := bif imaginary i then -x else x

def spectral (M : ℕ → Cols.Pair) (s i : ℕ) (back : Bool) :=
  (((M (colIndex i)).get (imaginary i)).take s).data back

def basis (B : Chart) (i l : ℕ) :=
  val (coord (beam B l) (imaginary i)) (colIndex i)

theorem signed_eq (B : Chart) (i l : ℕ) :
    Cascade.signed (beam B l) (small+i) = flipSign i (basis B i l) := by
  have sm : small = 10 := rfl
  change _ = (bif !(Nat.beq ((10+i)%2) 0) then
    -val (coord (beam B l) (!(Nat.beq ((10+i)%2) 0))) ((10+i)/2)
    else val (coord (beam B l) (!(Nat.beq ((10+i)%2) 0))) ((10+i)/2))
  by_cases h : (10+i)%2 = 0
  · simp [sm,Cascade.signed,h,coord]
  · have hb : Nat.beq ((10+i)%2) 0 = false := by simp [← Bool.not_eq_true,h]
    simp [sm,Cascade.signed,h,hb,coord]

theorem spectral_ok {M : ℕ → Cols.Pair} {B : Chart} {s i : ℕ}
    (hm : Cols.Correct 91 B M) (hs : s ≤ B.size) (hu : s ≤ 11200)
    (hi : i < 172) (back : Bool) :
    Represents back 128 s (2^47) (2^48) (spectral M s i back) (basis B i) := by
  have hj : colIndex i < 91 := by change (10+i)/2 < 91; omega
  exact ((hm _ hj (imaginary i)).take hs hu).rep back

theorem inner_eq {n : ℕ} {x y : Data} {f g : ℕ → ℤ}
    (hn : 0 < n) (hu : n ≤ 11200)
    (hx : Represents false 128 n (2^63) (2^64) x f)
    (hy : Represents true 128 n (2^47) (2^48) y g) :
    Radix.inner 128 n (2^63) (2^47) x y = ∑ i ∈ range n, f i * g i := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  have hw : (∑ i ∈ range n, p i)*2^48 < base 128 := by
    have le : (∑ i ∈ range n, p i) ≤ 11200*2^64 := by
      calc
        _ ≤ ∑ _ ∈ range n, 2^64 := sum_le_sum fun i hi => (hp i (mem_range.mp hi)).1
        _ = n*2^64 := by simp
        _ ≤ 11200*2^64 := Nat.mul_le_mul_right _ hu
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (by decide)
  change (((raw 128 n (forward 128 n p) (backward 128 n q) + n*(2^63*2^47) : ℕ) : ℤ)
    - ((2^63*(∑ i ∈ range n, q i) + 2^47*(∑ i ∈ range n, p i) : ℕ) : ℤ)) = _
  rw [Slim.raw_sum hn hw (fun i hi => (hq i hi).1)]
  push_cast
  rw [show (n:ℤ)*1298074214633706907132624082305024 = ∑ _i ∈ range n, (1298074214633706907132624082305024:ℤ) by simp, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [(hp i (mem_range.mp hi)).2, (hq i (mem_range.mp hi)).2]
  push_cast
  ring

def cross (B : Chart) (u : Big) (s i j : ℕ) :=
  ∑ l ∈ range s, Cascade.signed (beam B l) (small+i) * Cascade.signed (beam B l) (small+j) * val u l

def spread (s q : ℕ) := (chunks false 128 (Dense.digit 32 q) 14 s 0).word

theorem spread_eq {s : ℕ} (q : ℕ) (hs : s ≤ 11200) :
    spread s q = forward 128 s (Dense.digit 32 q) := by
  rw [spread,chunks_eq _ _ _ _ _ _ (show s < 2^14 by omega)]
  simp only [Nat.zero_add]
  rfl

def dot (s i j : ℕ) (x y : Data) :=
  flipSign i (flipSign j (Radix.inner 128 s (2^63) (2^47) x y))

theorem dot_eq {M : ℕ → Cols.Pair} {B : Chart} {s i j : ℕ}
    (hm : Cols.Correct 91 B M) (hs : s ≤ B.size) (hu : s ≤ 11200)
    (hl : 0 < s) (hi : i < 172) (hj : j < 172)
    {Q : ℕ} {u : Big}
    (hQ : ∀ l, val u l = (Dense.digit 32 Q l : ℤ))
    (hbound : ∀ l, Dense.digit 32 Q l ≤ 65536) :
    dot s i j (weighted s (spread s Q) (spectral M s i false)) (spectral M s j true) =
      cross B u s i j := by
  rw [dot,spread_eq _ hu,inner_eq hl hu
    (weighted_eq hu (spectral_ok hm hs hu hi false) (fun l _ => hbound l))
    (spectral_ok hm hs hu hj true)]
  unfold cross
  simp only [signed_eq,hQ,flipSign]
  cases imaginary i <;> cases imaginary j <;>
    simp only [cond_true,cond_false,← Finset.sum_neg_distrib] <;>
    exact sum_congr rfl fun l _ => by ring

#print axioms dot_eq
end TrackHigh
