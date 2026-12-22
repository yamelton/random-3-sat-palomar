module
public import BypassPrice.Cert
import all BypassPrice.Cert
@[expose] public section


/-! Twenty dyadic blocks and six columns. Each proposed witness and
cost is a 64-bit digit. The certificate checks every digit against
the rational moment cap and the original plan coefficients. -/

open Finset ThreeSat ThreeSat.Stability
noncomputable section
namespace BypassFinite
namespace Pay

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i a => a && f i) n

theorem every_ok {n : ℕ} {f : ℕ → Bool} (h : every n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every n f && f n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
    · exact ih hl i hh
    · exact hr

def digit (word k j : ℕ) :=
  Nat.land (Nat.shiftRight word (64*(6*k+j))) (2^64-1)

def bNum (j : ℕ) := panel[j+1]!.2.2

def numer (y : ℕ) (p : ℕ → ℕ) (k j : ℕ) := y*p k*qNum j*2^(k+1)
def denom (j : ℕ) := 25600*bNum j

def tick (t : ℕ) : ℝ := (t:ℝ)/64
def charges (v k j : ℕ) := fee (digit v k j)

def cells (y : ℕ) (p : ℕ → ℕ) (t u v : ℕ) :=
  Nat.ble 1 y &&
    every 6 (fun j => Nat.ble 1 (bNum j) &&
      every 20 (fun k => cert (19*t) (digit u k j) (digit v k j) (numer y p k j) (denom j)))

theorem level_eq (t : ℕ) : level (19*t) = ratio (tick t) := by
  unfold level ratio tick
  push_cast
  ring

theorem cap_eq (j : ℕ) : B j = (bNum j:ℝ)/10^9 := by
  rw [B,hi]
  push_cast
  rfl

theorem slope_eq (y : ℕ) (p : ℕ → ℕ) (k j : ℕ) (h : 0 < bNum j) :
    (proposal y p).slope k j = (numer y p k j:ℝ)/denom j := by
  rw [Plan.slope,cap_eq]
  simp only [proposal,qc,blockWeight,numer,denom]
  push_cast
  field_simp
  ring

theorem valid {y t u v : ℕ} {p : ℕ → ℕ} (h : cells y p t u v = true) :
    (proposal y p).Valid (fun _ => ratio (tick t)) (charges v) := by
  rw [cells,Bool.and_eq_true,Nat.ble_eq] at h
  have hy : 0 < y := h.1
  have hj (j : ℕ) (hh : j < 6) := Bool.and_eq_true_iff.mp (every_ok h.2 j hh)
  have hp (j : ℕ) (hh : j < 6) : 0 < bNum j := Nat.ble_eq.mp (hj j hh).1
  constructor
  · change 0 < (y:ℝ)/100000
    positivity
  · intro k _
    change 0 ≤ (p k : ℝ) / 10^6
    positivity
  · intro j _
    change 0 ≤ (qNum j : ℝ) / 256
    positivity
  · intro j h'
    have hb := hp j h'
    rw [cap_eq]
    positivity
  · intro _ _
    change 1 ≤ ratio (tick t)
    unfold ratio tick
    exact le_add_of_nonneg_right (by positivity)
  · intro k hk j h'
    have hb := hp j h'
    have hden : 0 < denom j := by unfold denom;positivity
    refine ⟨coord (digit u k j),?_⟩
    rw [← level_eq,slope_eq y p k j hb]
    exact cert_ok hden (every_ok (hj j h').2 k hk)

#print axioms valid
end Pay
end BypassFinite
