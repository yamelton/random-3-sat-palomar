module
public import TrackBatch.WideGrid
import all TrackBatch.WideGrid
@[expose] public section


/-! All biased entries fit in 49 bits. Their sum and the sum of
the entries on the positive side of the bias are obtained by exact
reduction modulo one less than the lane radix. -/
namespace TrackBatch.Wide
open ThreeSat ThreeSat.Discount Radix Lanes Slices Columns Finset

set_option exponentiation.threshold 1024
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def mass (w x : Nat) := Nat.mod x (Nat.sub (Nat.pow 2 w) 1)

def flags (w n x : Nat) := pick w n 48 1 x

def upperWord (w n x : Nat) := Nat.land x (Nat.mul 562949953421311 (flags w n x))

def normGuard (w n : Nat) (z : Data) :=
  Nat.beq (pick w n 0 49 z.word) z.word &&
  Nat.beq (mass w z.word) z.total &&
  Nat.ble (Nat.add (Nat.mul 2 (mass w (upperWord w n z.word))) (Nat.mul n bias))
    (Nat.add (Nat.add (Nat.mul (Nat.mul 2 bias) (mass w (flags w n z.word))) z.total) limit)

theorem mass_eq {w n : Nat} {f : Nat → Nat} (_hw : 0 < w)
    (hu : (∑ i ∈ range n, f i) < base w - 1) :
    mass w (forward w n f) = ∑ i ∈ range n, f i := by
  have hp : 0 < base w := by unfold base; positivity
  have hb : base w ≡ 1 [MOD (base w - 1)] := by
    change base w % (base w-1) = 1 % (base w-1)
    calc
      _ = ((base w-1)+1) % (base w-1) := by rw [Nat.sub_add_cancel hp]
      _ = _ := Nat.add_mod_left _ _
  have he (m : Nat) : forward w m f ≡ ∑ i ∈ range m, f i [MOD (base w-1)] := by
    unfold forward
    induction m with
    | zero => rw [sum_range_zero,sum_range_zero]
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ]
      exact ih.add (by simpa only [one_pow,mul_one] using (hb.pow m).mul_left (f m))
  exact Eq.trans (he n) (Nat.mod_eq_of_lt hu)

private theorem mask_extract {w n z : Nat} (hw : 49 ≤ w)
    (h : pick w n 0 49 z = z) :
    ∃ f : Nat → Nat, forward w n f = z ∧ ∀ i < n, f i < 2^49 := by
  have hmask : tiles w n (2^49-1) < base w ^ n := by
    rw [tiles_eq]
    refine forward_lt fun i _ => lt_of_lt_of_le (by decide : 2^49-1 < 2^49) ?_
    exact Nat.pow_le_pow_right (by decide) hw
  have hz : z < base w ^ n := by
    rw [← h]
    exact lt_of_le_of_lt Nat.and_le_right hmask
  let f := fun i => lane w z i &&& (2^49-1)
  refine ⟨f,?_,fun i _ => lt_of_le_of_lt Nat.and_le_right (by decide)⟩
  have hs := pick_eq (w:=w) (n:=n) (t:=0) (len:=49) (f:=lane w z) (by omega)
    (fun i _ => lane_lt _ _ _)
  rw [← rebuild hz,h] at hs
  simpa only [Nat.shiftRight_zero] using hs.symm

private def flag (x : Nat) := (x >>> 48) &&& (2^1-1)
private def high (x : Nat) := x &&& (562949953421311*flag x)

private theorem size_flag (x : Nat) : flag x < 2^49 :=
  lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem sign (x : Nat) (h : x < 2^49) :
    absDigit bias x + 2*bias*flag x + x = 2*high x + bias := by
  have hx : flag x = x/281474976710656 := by
    unfold flag
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    change x / 281474976710656 % 2 = _
    omega
  have hb : bias = 281474976710656 := by decide
  change x-bias+(bias-x)+2*bias*flag x+x = _
  unfold high
  by_cases u : x < 281474976710656
  · rw [show flag x = 0 by omega, Nat.mul_zero,Nat.and_zero]
    omega
  · rw [show flag x = 1 by omega,Nat.mul_one,Nat.mul_one]
    rw [show 562949953421311 = 2^49-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]
    omega

private theorem mass_small {w n : Nat} {f : Nat → Nat} (hw : 96 ≤ w) (hn : n ≤ 4096)
    (hf : ∀ i < n, f i < 2^49) :
    mass w (forward w n f) = ∑ i ∈ range n, f i := by
  apply mass_eq (by omega)
  calc
    _ ≤ ∑ _i ∈ range n, 2^49 := sum_le_sum fun i hi => (hf i (mem_range.mp hi)).le
    _ = n*2^49 := by simp
    _ ≤ 4096*2^49 := Nat.mul_le_mul_right _ hn
    _ < 2^96-1 := by decide
    _ ≤ base w - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hw) _

theorem norm_forward {w n : Nat} {z : Data} (hw : 96 ≤ w) (hn : n ≤ 4096)
    (h : normGuard w n z = true) :
    ∃ f : Nat → Nat, z = packed false w n f ∧ (∀ i < n, f i < 2^49) ∧
      (∑ i ∈ range n, absDigit bias (f i)) ≤ limit := by
  simp only [normGuard,Nat.beq_eq,Nat.ble_eq,Bool.and_eq_true] at h
  obtain ⟨f,hz,hf⟩ := mask_extract (by omega) h.1.1
  have hwb : 2^49 ≤ base w := Nat.pow_le_pow_right (by decide) (by omega)
  have hfw (i : Nat) (hi : i < n) := lt_of_lt_of_le (hf i hi) hwb
  have flagsEq : flags w n z.word = forward w n (flag ∘ f) := by
    rw [flags,← hz,pick_eq (by omega) hfw]
    rfl
  have highEq : upperWord w n z.word = forward w n (high ∘ f) := by
    have hu (i : Nat) (_ : i < n) : 562949953421311 * flag (f i) < base w := by
      have hh : flag (f i) ≤ 1 := Nat.and_le_right
      exact lt_of_lt_of_le (by omega) hwb
    change z.word &&& (562949953421311 * flags w n z.word) = _
    rw [flagsEq,← hz,Lanes.mul]
    exact Lanes.land hfw hu
  have t := h.1.2
  rw [← hz,mass_small hw hn hf] at t
  refine ⟨f,?_,hf,?_⟩
  · rcases z with ⟨u,v⟩
    exact congrArg₂ Data.mk hz.symm t.symm
  have hnrm := h.2
  change 2 * mass w (upperWord w n z.word) + n*bias ≤
      2*bias*mass w (flags w n z.word) + z.total + limit at hnrm
  rw [flagsEq,highEq,mass_small hw hn
        (f:=high ∘ f) (fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi)),
      mass_small hw hn (f:=flag ∘ f) (fun _ _ => size_flag _),← t] at hnrm
  have hs := sum_congr (s₁:=range n) rfl (fun i hi => sign (f i) (hf i (mem_range.mp hi)))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at hs
  simp only [Function.comp_apply] at hnrm
  omega

end TrackBatch.Wide
