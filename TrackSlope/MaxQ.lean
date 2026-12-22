module
public import TrackSlope.Lanes
import all TrackSlope.Lanes
public import TrackSlope.Row
import all TrackSlope.Row
@[expose] public section


/-! A packed certificate for the column maxima used by Cascade.high.
The row words may contain arbitrary data above the last used lane. -/
namespace TrackSlope.MaxQ
open ThreeSat TrackBatch TrackPower
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def reduce (q : ℕ → ℕ) (r s : ℕ) :=
  let mask := full s
  let marked := sent s
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => merge marked a (Nat.land (q i) mask)) r

def peak (q : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | i+1,j => max (peak q i j) (Dense.digit 32 (q i) j)

def Bounded (q : ℕ → ℕ) (r s : ℕ) := ∀ i < r, ∀ j < s, Dense.digit 32 (q i) j ≤ 65536

variable {q : ℕ → ℕ} {r s : ℕ} {T : Array Linear.Big}

theorem reduced (h : Bounded q r s) :
    reduce q r s = pack s (peak q r) ∧ ∀ j < s, peak q r j ≤ 65536 := by
  induction r with
  | zero =>
    change (0:ℕ) = pack s (peak q 0) ∧ _
    simp [pack,Radix.forward,peak]
  | succ r ih =>
    obtain ⟨he,hb⟩ := ih (fun i hi => h i (by omega))
    have ht := h r (by omega)
    constructor
    · change merge (sent s) (reduce q r s) ((q r) &&& full s) = _
      rw [he,clip,merge_eq _ _ _ hb ht]
      rfl
    · intro j hj
      rw [peak]
      exact max_le (hb j hj) (ht j hj)

theorem digit_eq (h : Bounded q r s) (j : ℕ) :
    Dense.digit 32 (reduce q r s) j = if j < s then peak q r j else 0 := by
  obtain ⟨he,hb⟩ := reduced h
  have hw (i : ℕ) (hi : i < s) : peak q r i < 2 ^ 32 :=
    (hb i hi).trans_lt (by decide)
  rw [he]
  split
  · next hj => exact Acc.digit_forward _ _ _ hw j hj
  · next hj =>
      have hs := pack_lt s _ hw
      have hd : pack s (peak q r) < (2^32)^j :=
        hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
      rw [Dense.digit_eq,Nat.div_eq_of_lt hd,Nat.zero_mod]

theorem data_bound (h : Bounded q r s) (j : ℕ) : Dense.digit 32 (reduce q r s) j ≤ 65536 := by
  rw [digit_eq h]
  split
  · exact (reduced h).2 _ (by assumption)
  · exact Nat.zero_le _

theorem maximum_succ (n : ℕ) (f : ℕ → ℤ) :
    Cascade.maximum (n+1) f = max (Cascade.maximum n f) (f n) := by
  rw [Cascade.maximum,Array.range_succ,Array.foldl_append]
  rfl

abbrev Prices (T : Array Linear.Big) (q : ℕ → ℕ) (r s : ℕ) :=
  TrackPower.Window.PricesOK T r s (fun i j => Dense.digit 32 (q i) j)

theorem bounded (h : Prices T q r s) : Bounded q r s := fun i hi j hj => (h i hi j hj).2

theorem maximum_eq (h : Prices T q r s) (j : ℕ) (hj : j < s) :
    Cascade.maximum r (fun i => Linear.val (Radar.get T i) j) = (peak q r j:ℤ) := by
  induction r with
  | zero => unfold Cascade.maximum; rw [show Array.range 0 = #[] from Array.eq_empty_of_size_eq_zero (by simp)]; rfl
  | succ r ih =>
    rw [maximum_succ,ih (fun i hi => h i (by omega)),(h r (by omega) j hj).1,
      peak,Nat.cast_max]

theorem maxQ_eq (h : Prices T q r s) (j : ℕ) :
    Linear.val (Cascade.maxQ T r s) j = (Dense.digit 32 (reduce q r s) j:ℤ) := by
  rw [digit_eq (bounded h),Cascade.maxQ]
  split
  · next hj => rw [Linear.val_tab _ hj,maximum_eq h j hj]
  · next hj =>
      rw [Linear.val,Linear.tab,Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega)]
      rfl

theorem bound (h : Prices T q r s) (j : ℕ) : Dense.digit 32 (reduce q r s) j ≤ 65536 :=
  data_bound (bounded h) j

#print axioms maxQ_eq
#print axioms bound
end TrackSlope.MaxQ
