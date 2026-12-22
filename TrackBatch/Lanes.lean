module
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.ModEq
@[expose] public section


/-! Independent arithmetic lanes in an integer. In particular,
a masked shift simultaneously performs a fixed-point division
on every lane, with no carry from neighboring lanes. -/
namespace TrackBatch.Lanes
open Radix Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def lane (w z i : Nat) :=
  Nat.land (Nat.shiftRight z (Nat.mul w i)) (Nat.sub (Nat.pow 2 w) 1)

def tiles (w n v : Nat) :=
  Nat.mul v (bif Nat.beq w 0 then n else
    Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1))

def pick (w n offset len z : Nat) :=
  Nat.land (Nat.shiftRight z offset) (tiles w n (Nat.sub (Nat.pow 2 len) 1))

theorem lane_eq (w z i : Nat) : lane w z i = z / base w ^ i % base w := by
  change ((z >>> (w*i)) &&& (2^w-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem lane_lt (w z i : Nat) : lane w z i < base w := by
  rw [lane_eq]
  exact Nat.mod_lt _ (by unfold base; positivity)

theorem split (w n : Nat) (f : Nat → Nat) :
    forward w (n+1) f = f 0 + forward w n (fun i => f (i+1))*base w := by
  unfold forward
  rw [sum_range_succ',pow_zero,mul_one,add_comm,sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ,mul_assoc]

private theorem geom (b n : Nat) (hb : 1 < b) :
    (b^n-1)/(b-1) = ∑ i ∈ range n, b^i := by
  have he : (∑ i ∈ range n, b^i)*(b-1) + 1 = b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_mul, add_right_comm _ _ 1, ih,
        add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb.le,pow_succ]
  rw [← he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem tiles_eq (w n v : Nat) : tiles w n v = forward w n (fun _ => v) := by
  by_cases h : w = 0
  · subst w
    change v*n = _
    simp [forward,base,Nat.mul_comm]
  have hb : Nat.beq w 0 = false := Bool.eq_false_iff.mpr (by simpa using h)
  rw [tiles,hb,cond_false]
  change v * (((1 <<< (w*n))-1)/(2^w-1)) = _
  rw [Nat.shiftLeft_eq,one_mul,pow_mul,geom _ _ (by exact one_lt_pow₀ (by decide : 1 < (2:Nat)) h),mul_sum]
  rfl

theorem forward_lt {w n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i < base w) :
    forward w n f < base w ^ n := by
  induction n generalizing f with
  | zero => simp [forward]
  | succ n ih =>
    have hu := ih (f:=fun i => f (i+1)) (fun i hi => h _ (by omega))
    rw [split,pow_succ]
    exact lt_of_lt_of_le (Nat.add_lt_add_right (h 0 (by omega)) _)
      (by rw [add_comm,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hu)

theorem lane_forward {w n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i < base w)
    (j : Nat) (hj : j < n) :
    lane w (forward w n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [split,lane_eq]
    have hz := h 0 (by omega)
    cases j with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hz]
    | succ j =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ ((Nat.zero_le _).trans_lt hz),Nat.div_eq_of_lt hz,Nat.zero_add]
      exact (lane_eq _ _ _).symm.trans <|
        ih (f:=fun i => f (i+1)) (fun i hi => h _ (by omega)) j (by omega)

theorem restore (w n z : Nat) :
    forward w n (lane w z) + (z/base w^n)*base w^n = z := by
  unfold forward
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,lane_eq,← Nat.div_div_eq_div_mul]
    rw [show (z/base w^n/base w)*(base w^n*base w) =
        base w*(z/base w^n/base w)*base w^n by ring]
    rw [add_assoc,← add_mul,Nat.mod_add_div]
    exact ih

theorem rebuild {w n z : Nat} (h : z < base w ^ n) :
    z = forward w n (lane w z) := by
  have he := restore w n z
  rw [Nat.div_eq_of_lt h,zero_mul,add_zero] at he
  exact he.symm

theorem add (w n : Nat) (f g : Nat → Nat) :
    forward w n f + forward w n g = forward w n (fun i => f i + g i) := by
  simp only [forward,add_mul,sum_add_distrib]

theorem mul (w n t : Nat) (f : Nat → Nat) :
    t * forward w n f = forward w n (fun i => t * f i) := by
  simp only [forward,mul_sum,mul_assoc]

theorem sub (w n : Nat) (f g : Nat → Nat) (h : ∀ i < n, g i ≤ f i) :
    forward w n f - forward w n g = forward w n (fun i => f i - g i) := by
  have he : forward w n (fun i => f i - g i) + forward w n g = forward w n f := by
    rw [add]
    exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (h i (mem_range.mp hi))]
  omega

theorem forward_congr (w n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    forward w n f = forward w n g :=
  sum_congr rfl fun i hi => by rw [h _ (mem_range.mp hi)]

theorem land {w n : Nat} {f g : Nat → Nat} (hf : ∀ i < n, f i < base w)
    (hg : ∀ i < n, g i < base w) :
    forward w n f &&& forward w n g = forward w n (fun i => f i &&& g i) := by
  refine (rebuild (lt_of_le_of_lt Nat.and_le_left (forward_lt hf))).trans ?_
  apply forward_congr
  intro i hi
  rw [← lane_forward hf i hi,← lane_forward hg i hi]
  let x := forward w n f
  let y := forward w n g
  change (((x &&& y) >>> (w*i)) &&& (2^w-1)) =
    (((x >>> (w*i)) &&& (2^w-1)) &&& ((y >>> (w*i)) &&& (2^w-1)))
  rw [Nat.shiftRight_and_distrib]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  grind

private theorem restrain (w j t len x y : Nat) (h : t+len ≤ w)
    (hy : lane w y j = 2^len-1) :
    lane w ((x >>> t) &&& y) j = (lane w x j >>> t) &&& (2^len-1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change Nat.testBit ((((x >>> t) &&& y) >>> (w*j)) &&& (2^w-1)) k = _
  have hx := congrArg (fun z => Nat.testBit z k) hy
  change Nat.testBit ((y >>> (w*j)) &&& (2^w-1)) k = _ at hx
  change _ = Nat.testBit (((((x >>> (w*j)) &&& (2^w-1)) >>> t)) &&& (2^len-1)) k
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at hx ⊢
  rw [show t+(w*j+k) = w*j+(t+k) by omega]
  by_cases hk : k < len
  · have hh : t+k < w := by omega
    have hw : k < w := by omega
    simp [hk,hh,hw] at hx ⊢
    simp [hx]
  · have hf : ¬ k < len := hk
    simp [hf] at hx ⊢
    grind

theorem pick_eq {w n t len : Nat} {f : Nat → Nat} (h : t+len ≤ w)
    (hf : ∀ i < n, f i < base w) :
    pick w n t len (forward w n f) =
      forward w n (fun i => (f i >>> t) &&& (2^len-1)) := by
  have hm (i : Nat) (_ : i < n) : 2^len-1 < base w := by
    have hp : (0:Nat) < 2^len := by positivity
    have he : 2^len ≤ base w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  change (forward w n f >>> t) &&& tiles w n (2^len-1) = _
  rw [tiles_eq]
  refine (rebuild (lt_of_le_of_lt Nat.and_le_right (forward_lt (f:=fun _ => 2^len-1) hm))).trans ?_
  apply forward_congr
  intro i hi
  rw [restrain _ _ _ _ _ _ h (lane_forward (f:=fun _ => 2^len-1) hm i hi),lane_forward hf i hi]

end TrackBatch.Lanes
