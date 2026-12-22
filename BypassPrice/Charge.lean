module
public import BypassPrice.Valid
import all BypassPrice.Valid
@[expose] public section


/-! Scale the complete charge by 2^20 · 10^39. The same scale covers
each dyadic weight times a cubic cap and the last geometric tail. -/

open Finset ThreeSat ThreeSat.Stability
noncomputable section
namespace BypassFinite
namespace Pay

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def count (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + f i) n

theorem count_cast (n : ℕ) (f : ℕ → ℕ) : (count n f : ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    change ((count n f + f n : ℕ) : ℝ) = _
    rw [Nat.cast_add,ih,sum_range_succ]

def scale : ℕ := 2^20 * 10^39
def cents : ℕ := 2^20 * 10^28
def item (v k j : ℕ) := 2^(19-k) * bNum j ^ 3 * digit v k j
def tail (t j : ℕ) := bNum j ^ 3 * (19*t) * 31250000
def cost (t v : ℕ) := count 6 fun j => count 20 (fun k => item v k j) + tail t j

def baseFee (f : ℕ) : ℝ := f/10^6

def checked (y : ℕ) (p : ℕ → ℕ) (f t u v : ℕ) :=
  cells y p t u v && Nat.ble (cost t v + y*f*cents) (y*(133+t)*100*cents)

theorem item_cast (v j : ℕ) {k : ℕ} (hk : k < 20) :
    (item v k j:ℝ) = (scale:ℝ) * (blockWeight k * B j^3 * charges v k j) := by
  rw [cap_eq]
  unfold item blockWeight charges fee
  push_cast
  have he : (2:ℝ)^20 = 2^(19-k)*2^(k+1) := by
    rw [← pow_add,show 19-k+(k+1)=20 by omega]
  rw [show (scale : ℝ) = 2^20 * 10^39 by norm_num [scale],he]
  field_simp

theorem tail_cast (t j : ℕ) :
    (tail t j:ℝ) = (scale:ℝ) * (1/(2:ℝ)^20 * (ratio (tick t)-1) * B j^3) := by
  rw [cap_eq,← level_eq]
  unfold level scale tail
  push_cast
  ring

theorem cost_cast (y : ℕ) (p : ℕ → ℕ) (t v : ℕ) :
    (cost t v:ℝ) = (scale:ℝ) *
      (proposal y p).charge (fun _ => ratio (tick t)) (charges v) := by
  simp only [cost,count_cast,Plan.charge,proposal,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add,count_cast,mul_add,mul_sum,tail_cast]
  congr 1
  exact sum_congr rfl fun k hk => item_cast v j (mem_range.mp hk)

theorem paid {y f t u v : ℕ} {p : ℕ → ℕ} (h : checked y p f t u v = true) :
    (proposal y p).Paid (baseFee f) (tick t) := by
  rw [checked,Bool.and_eq_true,Nat.ble_eq] at h
  refine ⟨charges v, valid h.1, ?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < (scale:ℝ) by unfold scale;positivity)).mp
  rw [← cost_cast]
  have hh := lift_le h.2
  unfold cents at hh
  push_cast at hh
  simp only [proposal,knot,tick,baseFee,scale]
  push_cast
  linarith only [hh]

#print axioms paid
end Pay
end BypassFinite
