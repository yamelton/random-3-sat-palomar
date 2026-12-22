module
public import TrackTint.Radix
import all TrackTint.Radix
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-!
Compute componentwise maxima of packed 32-bit lanes. With inputs at
most 65536, bit 17 can serve as a comparison flag. Adding it to every
lane prevents a borrow, and subtracting the shifted flags makes a mask
of the lower 17 bits exactly where the new entry is larger or equal.
-/
namespace TrackSlope.MaxQ
open TrackBatch TrackPower Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev W := 32
abbrev flag := 131072
abbrev base := 4294967296

def full (n : ℕ) := Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1
def sent (n : ℕ) := Nat.shiftLeft (Nat.div (full n) 4294967295) 17

def merge (guard x y : ℕ) :=
  let d := Nat.sub (Nat.add y guard) x
  let marked := Nat.land d guard
  let mask := Nat.sub marked (Nat.shiftRight marked 17)
  Nat.add x (Nat.land d mask)

def pair (n x y : ℕ) := merge (sent n) x (Nat.land y (full n))

def pack (n : ℕ) (f : ℕ → ℕ) := Radix.forward W n f

private theorem pack_succ (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = f 0 + base*pack n (fun i => f (i+1)) := by
  simp only [pack,Radix.forward,show Radix.base W = base by decide,
    sum_range_succ',pow_succ',pow_zero,mul_one,mul_sum]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  simp only [pack,Radix.forward,add_mul,sum_add_distrib]

private theorem pack_sub (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have t : pack n (fun i => f i - g i) + pack n g = pack n f := by
    rw [pack_add,pack,pack,Radix.forward,Radix.forward]
    exact sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (h i (mem_range.mp hi))]
  rw [← t,Nat.add_sub_cancel]

private theorem pack_mul (n d : ℕ) (f : ℕ → ℕ) :
    pack n (fun i => f i*d) = pack n f * d := by
  simp only [pack,Radix.forward,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem pack_lt (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < base) :
    pack n f < (Radix.base W)^n := by
  induction n generalizing f with
  | zero => simp [pack,Radix.forward]
  | succ n ih =>
    rw [pack_succ,pow_succ']
    have he := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    change f 0 + base * _ < base * _
    have h0 := h 0 (by omega)
    unfold base at *
    omega

private theorem and_pair (a b x y : ℕ) (ha : a < base) (hb : b < base) :
    ((a+base*x) &&& (b+base*y)) = (a &&& b)+base*(x &&& y) := by
  have hu : base = 2^32 := by decide
  rw [hu] at ha hb ⊢
  conv_lhs => rw [← Nat.mod_add_div ((a+2^32*x) &&& (b+2^32*y)) (2^32)]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.zero_add,Nat.zero_add]

private theorem pack_and (n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < base) (hg : ∀ i < n, g i < base) :
    (pack n f &&& pack n g) = pack n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack,Radix.forward]
  | succ n ih =>
    rw [pack_succ,pack_succ,pack_succ,and_pair _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega)),
      ih _ _ (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

theorem full_eq (n : ℕ) : full n = (Radix.base W)^n-1 := by
  change (1 <<< (W*n))-1 = _
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

private theorem units (n : ℕ) : pack n (fun _ => 1)*4294967295 + 1 = Radix.base W ^ n := by
  induction n with
  | zero => simp [pack,Radix.forward]
  | succ n ih =>
    rw [pack_succ,pow_succ',← ih,show Radix.base W = base by decide]
    unfold base
    ring

theorem sent_eq (n : ℕ) : sent n = pack n (fun _ => flag) := by
  change (full n / 4294967295) <<< 17 = _
  rw [full_eq,← units,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide),Nat.shiftLeft_eq]
  simpa only [one_mul,show 2^17 = flag by decide] using (pack_mul n flag (fun _ => 1)).symm

theorem clip (n z : ℕ) : (z &&& full n) = pack n (Dense.digit W z) := by
  rw [full_eq,show Radix.base W ^ n = 2^(W*n) by rw [Radix.base,pow_mul],
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  have he := congrArg (fun u => u % (Radix.base W)^n) (TrackTint.reconstruct W n z)
  have hb : ∀ i < n, Dense.digit W z i < base := by
    intro i _
    rw [Dense.digit_eq]
    exact Nat.mod_lt _ (by decide)
  have hl := pack_lt n _ hb
  change (pack n (Dense.digit W z) + _*(Radix.base W)^n) % (Radix.base W)^n = _ at he
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl] at he
  exact he.symm

private def step (a b : ℕ) := b+flag-a
private def test (a b : ℕ) := if a ≤ b then 1 else 0

private theorem flag_eq (a b : ℕ) (ha : a ≤ 65536) (hb : b ≤ 65536) :
    (step a b &&& flag) = test a b * flag := by
  have eq : flag = 2^17 := by decide
  conv_lhs => rw [← Nat.mod_add_div (step a b &&& flag) (2^17)]
  rw [eq,Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.mod_self,Nat.and_zero,
    Nat.div_self (by decide),Nat.and_one_is_mod]
  unfold step test flag
  split <;> omega

private theorem max_eq (a b : ℕ) (hb : b ≤ 65536) :
    a + (step a b &&& (test a b*flag-test a b)) = max a b := by
  by_cases h : a ≤ b
  · rw [test,if_pos h,one_mul,show flag = 2^17 by decide,Nat.and_two_pow_sub_one_eq_mod]
    unfold step flag
    omega
  · simp [test,h,max_eq_left (le_of_not_ge h)]

theorem merge_eq (n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i ≤ 65536) (hg : ∀ i < n, g i ≤ 65536) :
    merge (sent n) (pack n f) (pack n g) = pack n (fun i => max (f i) (g i)) := by
  let d := fun i => step (f i) (g i)
  let b := fun i => test (f i) (g i)
  have hd : ∀ i < n, d i < base := by
    intro i hi
    have := hg i hi
    unfold d step flag base
    omega
  have hb : ∀ i, b i ≤ 1 := by intro i; unfold b test; split <;> omega
  have h₁ : pack n g + sent n - pack n f = pack n d := by
    rw [sent_eq,pack_add,pack_sub _ _ _ (fun i hi => by have := hf i hi; unfold flag; omega)]
    rfl
  have h₂ : (pack n d &&& sent n) = pack n b * flag := by
    rw [sent_eq,pack_and _ _ _ hd (fun _ _ => by decide),← pack_mul]
    unfold pack Radix.forward
    exact sum_congr rfl fun i hi => congrArg (· * Radix.base W ^ i)
      (flag_eq _ _ (hf i (mem_range.mp hi)) (hg i (mem_range.mp hi)))
  have h₃ : (pack n b * flag) >>> 17 = pack n b := by
    rw [Nat.shiftRight_eq_div_pow,show 2^17 = flag by decide,Nat.mul_div_cancel _ (by decide)]
  have h₄ (i : ℕ) (_ : i < n) : b i ≤ b i*flag := by unfold flag; omega
  have h₅ (i : ℕ) (_ : i < n) : b i*flag-b i < base := by
    have := hb i
    unfold flag base
    omega
  change pack n f + ((pack n g + sent n - pack n f) &&&
    (((pack n g + sent n - pack n f) &&& sent n) -
    (((pack n g + sent n - pack n f) &&& sent n) >>> 17))) = _
  rw [h₁,h₂,h₃,← pack_mul,pack_sub _ _ _ h₄,pack_and _ _ _ hd h₅,pack_add]
  unfold pack Radix.forward
  exact sum_congr rfl fun i hi => congrArg (· * Radix.base W ^ i)
    (max_eq (f i) (g i) (hg i (mem_range.mp hi)))

end TrackSlope.MaxQ
