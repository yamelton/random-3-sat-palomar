module
public import TrackBatch.Radix
import all TrackBatch.Radix
public import TrackStability.Arithmetic
import all TrackStability.Arithmetic
public import TrackTint.Blocks
import all TrackTint.Blocks
@[expose] public section


/-!
Pack 2080 coefficients of the symmetric product list into each row.
An integer product, one shift and one mask give the inner product.
The sum of the unsigned digits is their word reduced modulo base−1.
-/
namespace TrackTint
open TrackBatch.Radix TrackStability Finset

def W : ℕ := 160
def M : ℕ := 2080
def A : ℕ := 2^64

theorem slice_eq (w z i : ℕ) :
    slice w z i = z / (base w)^i % base w := by
  change ((z >>> (w*i)) &&& (2^w-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem reconstruct (w n z : ℕ) :
    forward w n (slice w z) + (z/(base w)^n)*(base w)^n = z := by
  unfold forward
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,slice_eq,← Nat.div_div_eq_div_mul]
    rw [show (z/base w^n/base w)*(base w^n*base w) =
        base w*(z/base w^n/base w)*base w^n by ring]
    rw [add_assoc,← add_mul,Nat.mod_add_div]
    exact ih

theorem packed_sum (z n : ℕ) :
    forward W n (slice W z) ≡ ∑ i ∈ range n, slice W z i [MOD (base W - 1)] := by
  have hb : base W ≡ 1 [MOD (base W - 1)] := by decide
  unfold forward
  induction n with
  | zero => rw [sum_range_zero,sum_range_zero]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact ih.add (by simpa only [one_pow,mul_one] using (hb.pow n).mul_left (slice W z n))

def fits (z : ℕ) :=
  Nat.ble z (Nat.sub (Nat.shiftLeft 1 (Nat.mul W M)) 1)

def vector (z : ℕ) : Data := ⟨z,Nat.mod z (Nat.sub (Nat.pow 2 W) 1)⟩

private theorem forward_aux {w n z : ℕ}
    (h : Nat.ble z ((1 <<< (w*n))-1) = true) :
    forward w n (slice w z) = z := by
  have hl : z < base w ^ n := by
    rw [Nat.ble_eq,Nat.shiftLeft_eq,one_mul,pow_mul] at h
    have hp : 0 < (2^w)^n := by positivity
    unfold base
    omega
  have h := reconstruct w n z
  rwa [Nat.div_eq_of_lt hl,zero_mul,add_zero] at h

theorem forward_eq {z : ℕ} (h : fits z = true) :
    forward W M (slice W z) = z := forward_aux h

theorem total_eq {z c : ℕ} (h : fits z = true)
    (hc : M*c < base W - 1) (u : ∀ i < M, slice W z i ≤ c) :
    (vector z).total = ∑ i ∈ range M, slice W z i := by
  have hs : (∑ i ∈ range M, slice W z i) < base W - 1 := by
    refine lt_of_le_of_lt ?_ hc
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s := range M) (g := fun _ => c) (fun i hi => u i (mem_range.mp hi))
  have v := packed_sum z M
  rw [forward_eq h,Nat.ModEq,Nat.mod_eq_of_lt hs] at v
  exact v

def digitL (u i : ℕ) := slice W u i
def digitR (v i : ℕ) := slice W v (M-1-i)
def left (u i : ℕ) : ℤ := (digitL u i : ℤ) - ((2*A:ℕ):ℤ)
def right (v i : ℕ) : ℤ := (digitR v i : ℤ) - (A:ℤ)

theorem represents_L {u : ℕ} (hu : fits u = true) (h : ∀ i < M, digitL u i ≤ 4*A) :
    Represents false W M (2*A) (4*A) (vector u) (left u) := by
  refine ⟨digitL u,?_,fun i hi => ⟨h i hi,by simp [left]⟩⟩
  have he := total_eq (c:=4*A) hu (by decide) h
  change Data.mk u (vector u).total =
    Data.mk (forward W M (slice W u)) (∑ i ∈ range M, slice W u i)
  rw [forward_eq hu,he]

theorem represents_R {v : ℕ} (hv : fits v = true) (h : ∀ i < M, digitR v i ≤ 2*A) :
    Represents true W M A (2*A) (vector v) (right v) := by
  refine ⟨digitR v,?_,fun i hi => ⟨h i hi,by simp [right]⟩⟩
  have he : ∀ i < M, slice W v i ≤ 2*A := by
    intro i hi
    have hh := h (M-1-i) (by omega)
    rw [digitR,show M-1-(M-1-i) = i by omega] at hh
    exact hh
  have hs := total_eq (c:=2*A) hv (by decide) he
  have rev : backward W M (digitR v) = forward W M (slice W v) :=
    sum_range_reflect (fun i => slice W v i * base W ^ i) M
  change Data.mk v (vector v).total =
    Data.mk (backward W M (digitR v)) (∑ i ∈ range M, digitR v i)
  rw [rev,forward_eq hv,hs]
  exact congrArg (Data.mk v) (sum_range_reflect (slice W v) M).symm

def dot (u v : ℕ) :=
  Z.mk (pos W M (2*A) A (vector u) (vector v)) (neg (2*A) A (vector u) (vector v))

theorem dot_eq {u v : ℕ} (hu : fits u = true) (hv : fits v = true)
    (hl : ∀ i < M, digitL u i ≤ 4*A) (hr : ∀ i < M, digitR v i ≤ 2*A) :
    (dot u v).val = ∑ i ∈ range M, left u i * right v i :=
  inner_eq (by decide) (by decide) (represents_L hu hl) (represents_R hv hr)

end TrackTint
