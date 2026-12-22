module
public import TrackGrams.LaneRaw
import all TrackGrams.LaneRaw
@[expose] public section


/-! Simultaneous fixed-point products with an independent 1600-bit
digit for every column of the real Gram matrix. -/
namespace TrackGrams.Lane
open TrackBatch Radix Finset
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem gather_eq (f : ℕ → ℕ) (n : ℕ) : gather f n = forward width n f := by
  induction n with
  | zero => simp [gather,forward]
  | succ n ih =>
    change gather f n + (f n <<< (width*n)) = _
    rw [ih,Nat.shiftLeft_eq,pow_mul,forward,forward,sum_range_succ]
    rfl

theorem bitBound (p i : ℕ) : digit p i ≤ 2^640 := by
  change (p >>> (640*i)) &&& (2^640-1) ≤ _
  exact Nat.and_le_right.trans (Nat.sub_le _ _)

def Small (k : ℕ) (a : SignedBox) := a.lo ≤ 2^k ∧ a.hi ≤ 2^k

theorem baseBound (a : Averages) (i : ℕ) : Small 640 (a.get i) :=
  ⟨bitBound _ _,bitBound _ _⟩

theorem scaleBound (a : Averages) (p i : ℕ) :
    Small 900 ((a.get i).scale (digit p i)) := by
  obtain ⟨h₁,h₂⟩ := baseBound a i
  have h := bitBound p i
  change (digit p i*(a.get i).lo) >>> 384 ≤ 2^900 ∧
    (digit p i*(a.get i).hi + (2^384-1)) >>> 384 ≤ 2^900
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact ⟨le_trans (Nat.div_le_div_right (Nat.mul_le_mul h h₁)) (by decide +kernel),
    le_trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul h h₂) _)) (by decide +kernel)⟩

theorem productBound {x y : SignedBox} (hx : Small 900 x) (hy : Small 640 y) :
    Small 1160 (x.prod y) := by
  change (x.lo*y.lo) >>> 384 ≤ 2^1160 ∧ (x.hi*y.hi + (2^384-1)) >>> 384 ≤ 2^1160
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact ⟨le_trans (Nat.div_le_div_right (Nat.mul_le_mul hx.1 hy.1)) (by decide +kernel),
    le_trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hx.2 hy.2) _)) (by decide +kernel)⟩

variable {C : ℕ}

theorem round_mask {x k : ℕ} {f : ℕ → ℕ}
    (hx : x ≤ 2^900) (hk : k ≤ 2^384) (hf : ∀ i < C, f i ≤ 2^640) :
    ((x * forward width C f + Lanes.tiles width C k) >>> 384) &&& (allMask C) =
      forward width C (fun i => (x*f i+k) >>> 384) := by
  have hh (i : ℕ) (hi : i<C) : x*f i+k ≤ 2^900*2^640+2^384 :=
    Nat.add_le_add (Nat.mul_le_mul hx (hf i hi)) hk
  have he : x * forward width C f + Lanes.tiles width C k =
      forward width C (fun i => x*f i + k) := by
    rw [Lanes.mul,Lanes.tiles_eq,Lanes.add]
  rw [he]
  change Lanes.pick width C 384 1200 (forward width C (fun i => x*f i+k)) = _
  rw [Lanes.pick_eq (by decide) (fun i hi => (hh i hi).trans_lt (by decide +kernel))]
  apply Lanes.forward_congr
  intro i hi
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
  exact (hh i hi).trans_lt (by decide +kernel)

theorem tiles_zero (w n : ℕ) : Lanes.tiles w n 0 = 0 := by
  simp [Lanes.tiles_eq,forward]

theorem low_eq {x : ℕ} {f : ℕ → ℕ}
    (hx : x ≤ 2^900) (hf : ∀ i < C, f i ≤ 2^640) :
    Nat.land (Nat.shiftRight (Nat.mul x (gather f C)) 384) (allMask C) =
      forward width C (fun i => downMul x (f i)) := by
  have he := round_mask hx (show 0 ≤ 2^384 by decide) hf
  simp only [tiles_zero,Nat.add_zero] at he
  rw [gather_eq]
  exact he

theorem high_eq {x : ℕ} {f : ℕ → ℕ}
    (hx : x ≤ 2^900) (hf : ∀ i < C, f i ≤ 2^640) :
    Nat.land (Nat.shiftRight (Nat.add (Nat.mul x (gather f C)) (ceilMask C)) 384) (allMask C) =
      forward width C (fun i => upMul x (f i)) := by
  rw [gather_eq]
  exact round_mask hx (show 2^384-1 ≤ 2^384 by decide) hf

theorem mask_lt (b : Bool) : maskOf b < base width := by
  cases b <;> decide +kernel

theorem sign_eq (C : ℕ) (b : Bool) (f : ℕ → SignedBox) :
    (cond b (Nat.sub (allMask C) (encode C f).sign) (encode C f).sign) =
      forward width C (fun i => maskOf (xor b (f i).negative)) := by
  simp only [encode,gather_eq,Nat.sub_eq,show (allMask C) = forward width C (fun _ => mask) from Lanes.tiles_eq _ _ _]
  cases b with
  | false => simp
  | true =>
    rw [cond_true,Lanes.sub]
    · apply Lanes.forward_congr
      intro i hi
      cases (f i).negative <;> simp [maskOf]
    · intro i hi
      cases (f i).negative <;> simp [maskOf]

theorem select_eq {x : ℕ} (h : x ≤ 2^1160) (b : Bool) :
    x &&& maskOf b = cond b x 0 := by
  cases b
  · simp [maskOf]
  · change x &&& (2^1200-1) = x
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (h.trans_lt (by decide +kernel))]

end TrackGrams.Lane

