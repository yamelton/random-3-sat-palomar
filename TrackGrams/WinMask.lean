module
public import TrackBatch.Lanes
import all TrackBatch.Lanes
public import TrackMidpoint.Prefix
import all TrackMidpoint.Prefix
@[expose] public section


/-! Multiply every signed spectral coefficient in a packed column by
the matching 17-bit price. One mask selects the coefficients for a
single price bit across the whole column. -/
namespace TrackHigh
open TrackBatch Radix TrackMidpoint Finset
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

def place (n q x k : ℕ) :=
  Nat.land x (Nat.mul 562949953421311 (Lanes.pick 128 n k 1 q))

def overlay (n q x : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun k r => Nat.add r (Nat.shiftLeft (place n q x k) k)

theorem one_mask {a : ℕ} (h : a ≤ 2^48) (b : ℕ) :
    a &&& ((2^49-1)*(b%2)) = a*(b%2) := by
  have hb : b%2 = 0 ∨ b%2 = 1 := by omega
  rcases hb with hb | hb
  · simp [hb]
  · rw [hb,Nat.mul_one,Nat.mul_one,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem place_eq {n k : ℕ} {p q : ℕ → ℕ}
    (hp : ∀ i < n, p i ≤ 2^48) (hq : ∀ i < n, q i ≤ 65536) (hk : k < 17) :
    place n (forward 128 n q) (forward 128 n p) k =
      forward 128 n (fun i => p i * (q i / 2^k % 2)) := by
  change forward 128 n p &&& ((2^49-1)*Lanes.pick 128 n k 1 (forward 128 n q)) = _
  rw [Lanes.pick_eq (by omega) (fun i hi => lt_of_le_of_lt (hq i hi) (by decide)),Lanes.mul]
  simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  simp only [pow_one]
  rw [Lanes.land (fun i hi => lt_of_le_of_lt (hp i hi) (by decide))]
  · exact Lanes.forward_congr _ _ fun i hi => one_mask (hp i hi) _
  · intro i hi
    have hh := Nat.mod_lt (q i / 2^k) (show 0 < 2 by decide)
    unfold base
    omega

theorem overlay_eq {n : ℕ} {p q : ℕ → ℕ}
    (hp : ∀ i < n, p i ≤ 2^48) (hq : ∀ i < n, q i ≤ 65536) (k : ℕ) (hk : k ≤ 17) :
    overlay n (forward 128 n q) (forward 128 n p) k =
      forward 128 n (fun i => p i * (q i % 2^k)) := by
  induction k with
  | zero => simp [overlay,forward,Nat.mod_one]
  | succ k ih =>
    change overlay n (forward 128 n q) (forward 128 n p) k +
      (place n (forward 128 n q) (forward 128 n p) k <<< k) = _
    rw [ih (by omega),place_eq hp hq hk,Nat.shiftLeft_eq,Nat.mul_comm _ (2^k),Lanes.mul,Lanes.add]
    apply Lanes.forward_congr
    intro i hi
    rw [pow_succ,Nat.mod_mul]
    ring

def centered (n q x : ℕ) :=
  Nat.sub (Nat.add (overlay n q x 17) (Lanes.tiles 128 n (2^63))) (Nat.mul (2^47) q)

def weighted (n q : ℕ) (x : Data) : Data :=
  let word := centered n q x.word
  ⟨word,Nat.mod word 340282366920938463463374607431768211455⟩

def shifted (a b : ℕ) := a*b + 2^63 - 2^47*b

theorem shifted_ok {a b : ℕ} (ha : a ≤ 2^48) (hb : b ≤ 65536) :
    shifted a b ≤ 2^64 ∧ (shifted a b : ℤ) = ((a:ℤ)-2^47)*b + 2^63 := by
  have h : 2^47*b ≤ a*b+2^63 := by omega
  have hp := Nat.mul_le_mul_right b ha
  unfold shifted
  refine ⟨by omega,?_⟩
  rw [Int.natCast_sub h]
  push_cast
  ring

theorem centered_eq {n : ℕ} {p q : ℕ → ℕ}
    (hp : ∀ i < n, p i ≤ 2^48) (hq : ∀ i < n, q i ≤ 65536) :
    centered n (forward 128 n q) (forward 128 n p) =
      forward 128 n (fun i => shifted (p i) (q i)) := by
  have he : overlay n (forward 128 n q) (forward 128 n p) 17 =
      forward 128 n (fun i => p i * q i) := by
    rw [overlay_eq hp hq _ le_rfl]
    apply Lanes.forward_congr
    intro i hi
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (hq i hi) (by decide))]
  change overlay n (forward 128 n q) (forward 128 n p) 17 + Lanes.tiles 128 n (2^63) -
    2^47*forward 128 n q = _
  rw [he,Lanes.tiles_eq,Lanes.add,Lanes.mul]
  exact Lanes.sub _ _ _ _ fun i hi => by have := hq i hi; omega

theorem weighted_eq {n : ℕ} {q : ℕ → ℕ} {x : Data} {f : ℕ → ℤ}
    (hn : n ≤ 11200) (hx : Represents false 128 n (2^47) (2^48) x f)
    (hq : ∀ i < n, q i ≤ 65536) :
    Represents false 128 n (2^63) (2^64) (weighted n (forward 128 n q) x)
      (fun i => f i * q i) := by
  obtain ⟨p,rfl,hp⟩ := hx
  let g := fun i => shifted (p i) (q i)
  have he (i : ℕ) (hi : i < n) := shifted_ok (hp i hi).1 (hq i hi)
  refine ⟨g,?_,?_⟩
  · change Data.mk (centered n (forward 128 n q) (forward 128 n p))
      (centered n (forward 128 n q) (forward 128 n p) % (2^128-1)) =
      Data.mk (forward 128 n g) (∑ i ∈ range n, g i)
    rw [centered_eq (fun i hi => (hp i hi).1) hq,Cols.mod_sum]
    congr 1
    apply Nat.mod_eq_of_lt
    calc
      _ ≤ ∑ _ ∈ range n, 2^64 := sum_le_sum fun i hi => (he i (mem_range.mp hi)).1
      _ = n*2^64 := by simp
      _ ≤ 11200*2^64 := Nat.mul_le_mul_right _ hn
      _ < 2^128-1 := by decide
  · intro i hi
    refine ⟨(he i hi).1,?_⟩
    rw [show g i = _ from rfl,(he i hi).2,(hp i hi).2]
    push_cast
    ring

#print axioms weighted_eq
end TrackHigh
