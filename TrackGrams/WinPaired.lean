module
public import TrackGrams.WinSigns
import all TrackGrams.WinSigns
public import TrackBatch.Reblock
import all TrackBatch.Reblock
@[expose] public section

/-!
Each pair of rear rows has equal real coordinates and opposite imaginary
coordinates. Check that property directly on the second operand. Combine
the two *weighted* entries of the first operand by addition or subtraction.
The prices of the two beams need not agree.

The resulting 256-bit slots have their top halves free. Move the second
half of each word into those gaps with one split and a shift. The induced
permutation is the same on both sides of the dot product.
-/
namespace TrackHigh.Paired
open TrackBatch Radix Reblock Finset TrackMidpoint
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def weave (k z : ℕ) :=
  let t := Nat.mul 256 k
  Nat.add (Nat.land z (Nat.sub (Nat.shiftLeft 1 t) 1))
    (Nat.shiftLeft (Nat.shiftRight z t) 128)

def perm (k i : ℕ) := if i%2 = 0 then i/2 else k+i/2

theorem perm_lt {k i : ℕ} (hi : i < 2*k) : perm k i < 2*k := by
  unfold perm
  split <;> omega

theorem pairs (k : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (2*k), f i) = ∑ i ∈ range k, (f (2*i) + f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ _ (2*k+1),sum_range_succ _ (2*k),ih,
      sum_range_succ _ k,add_assoc]

theorem perm_sum (k : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (2*k), f (perm k i)) = ∑ i ∈ range (2*k), f i := by
  rw [pairs]
  conv_rhs => rw [two_mul,sum_range_add,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show perm k (2*i) = i by unfold perm; split <;> omega,
    show perm k (2*i+1) = k+i by unfold perm; split <;> omega]

theorem packed_weave {k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < 2*k, f i < base 256) :
    weave k (forward 256 (2*k) f) = forward 128 (2*k) (fun i => f (perm k i)) := by
  have hl := Lanes.forward_lt (w:=256) (n:=k) (f:=f) (fun i hi => hf i (by omega))
  change ((forward 256 (2*k) f &&& ((1 <<< (256*k))-1)) +
    ((forward 256 (2*k) f >>> (256*k)) <<< 128)) = _
  rw [Nat.shiftLeft_eq 1,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul,Nat.shiftLeft_eq]
  have hi : forward 256 (2*k) f =
      forward 256 k f + forward 256 k (fun j => f (k+j))*base 256^k := by
    rw [two_mul,front_add]
  rw [hi]
  change ((forward 256 k f + _ * base 256^k) % (base 256^k) +
    ((forward 256 k f + _ * base 256^k) / (base 256^k)) * base 128) = _
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_right _ _ ((Nat.zero_le _).trans_lt hl),Nat.div_eq_of_lt hl,zero_add,
    mul_comm _ (base 128),Lanes.mul,Lanes.add]
  conv_rhs => rw [mul_comm 2 k,packed_groups]
  refine Lanes.forward_congr _ _ fun i _ => ?_
  simp only [forward,sum_range_succ,range_zero,sum_empty,zero_add,add_zero,pow_zero,
    mul_one,pow_one,show perm k (2*i) = i by unfold perm; split <;> omega,
    show perm k (2*i+1) = k+i by unfold perm; split <;> omega]
  ring

theorem reverse_word (w n : ℕ) (f : ℕ → ℕ) :
    backward w n f = forward w n (fun i => f (n-1-i)) := by
  unfold backward
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [show n-1-(n-1-i) = i by omega]

theorem backward_weave {k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < 2*k, f i < base 256) :
    weave k (backward 256 (2*k) f) = backward 128 (2*k) (fun i => f (perm k i)) := by
  rw [reverse_word,packed_weave (fun i hi => hf _ (by omega)),reverse_word]
  refine Lanes.forward_congr _ _ fun i hi => congrArg f ?_
  unfold perm
  split <;> split <;> omega

def data (w : ℕ) : Data := ⟨w,Nat.mod w (2^128-1)⟩

private theorem sum_bound {n : ℕ} {p : ℕ → ℕ} (hn : n ≤ 11200)
    (hp : ∀ i < n, p i ≤ 2^65) : (∑ i ∈ range n, p i) ≤ 11200*2^65 := by
  calc
    _ ≤ ∑ _ ∈ range n, 2^65 := sum_le_sum fun i hi => hp _ (mem_range.mp hi)
    _ = n*2^65 := by simp
    _ ≤ 11200*2^65 := Nat.mul_le_mul_right _ hn

private theorem front_total {n : ℕ} {p : ℕ → ℕ} (hn : n ≤ 11200)
    (hp : ∀ i < n, p i ≤ 2^65) :
    (data (forward 128 n p)).total = ∑ i ∈ range n, p i := by
  change forward 128 n p % (2^128-1) = _
  rw [Cols.mod_sum,Nat.mod_eq_of_lt (lt_of_le_of_lt (sum_bound hn hp) (by decide))]

private theorem back_total {n : ℕ} {p : ℕ → ℕ} (hn : n ≤ 11200)
    (hp : ∀ i < n, p i ≤ 2^48) :
    (data (backward 128 n p)).total = ∑ i ∈ range n, p i := by
  rw [reverse_word,front_total hn,Finset.sum_range_reflect]
  intro i hi
  exact le_trans (hp _ (by omega)) (by decide)

theorem product_eq {n : ℕ} {p q : ℕ → ℕ} (hn : 0 < n) (hu : n ≤ 11200)
    (hp : ∀ i < n, p i ≤ 2^65) (hq : ∀ i < n, q i ≤ 2^48) :
    Radix.inner 128 n (2^64) (2^47)
      (data (forward 128 n p)) (data (backward 128 n q)) =
    ∑ i ∈ range n, ((p i : ℤ) - 2^64) * ((q i : ℤ) - 2^47) := by
  have hw : (∑ i ∈ range n, p i)*2^48 < base 128 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (sum_bound hu hp)) (by decide)
  unfold Radix.inner Radix.pos Radix.neg
  rw [front_total hu hp,back_total hu hq]
  change (((raw 128 n (forward 128 n p) (backward 128 n q) + n*(2^64*2^47) : ℕ) : ℤ)
    - ((2^64*(∑ i ∈ range n, q i) + 2^47*(∑ i ∈ range n, p i) : ℕ) : ℤ)) = _
  rw [Slim.raw_sum hn hw hq]
  push_cast
  rw [show (n:ℤ)*2596148429267413814265248164610048 =
      ∑ _i ∈ range n, (2596148429267413814265248164610048:ℤ) by simp,
    mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def merge (flip : Bool) (n x : ℕ) :=
  let a := even 128 n x
  let b := odd 128 n x
  bif flip then Nat.sub (Nat.add a (Lanes.tiles 256 n (2^64))) b else Nat.add a b

def combined (flip : Bool) (p : ℕ → ℕ) (i : ℕ) :=
  bif flip then p (2*i) + 2^64 - p (2*i+1) else p (2*i) + p (2*i+1)

theorem merge_eq {n : ℕ} {p : ℕ → ℕ} (flip : Bool) (hp : ∀ i < 2*n, p i ≤ 2^64) :
    merge flip n (forward 128 (2*n) p) = forward 256 n (combined flip p) := by
  obtain ⟨he,ho⟩ := even_odd (w:=128)
    (fun i hi => lt_of_le_of_lt (hp i hi) (by decide))
  unfold merge
  rw [he,ho]
  cases flip
  · exact Lanes.add _ _ _ _
  · change forward 256 n _ + Lanes.tiles 256 n (2^64) - forward 256 n _ = _
    rw [Lanes.tiles_eq,Lanes.add]
    exact Lanes.sub _ _ _ _ fun i hi => by have := hp (2*i+1) (by omega); omega

theorem combined_bound {n : ℕ} {p : ℕ → ℕ} (flip : Bool) (hp : ∀ i < 2*n, p i ≤ 2^64)
    (i : ℕ) (hi : i < n) : combined flip p i ≤ 2^65 := by
  have := hp (2*i) (by omega)
  have := hp (2*i+1) (by omega)
  cases flip <;> simp only [combined,Bool.cond_false,Bool.cond_true] <;> omega

def paired (flip : Bool) (n y : ℕ) :=
  let a := odd 128 n y
  let b := even 128 n y
  bif flip then Nat.beq (Nat.add a b) (Lanes.tiles 256 n (2^48)) else Nat.beq a b

private theorem read_back {n : ℕ} {p : ℕ → ℕ} (hp : ∀ i < n, p i < base 256)
    {i : ℕ} (hi : i < n) :
    Lanes.lane 256 (backward 256 n p) (n-1-i) = p i := by
  rw [reverse_word,Lanes.lane_forward (fun j hj => hp _ (by omega)) _ (by omega)]
  exact congrArg p (by omega)

theorem paired_eq {n : ℕ} {q : ℕ → ℕ} (flip : Bool) (hq : ∀ i < 2*n, q i ≤ 2^48)
    (h : paired flip n (backward 128 (2*n) q) = true) (i : ℕ) (hi : i < n) :
    (q (2*i+1) : ℤ) - 2^47 =
      (bif flip then -((q (2*i) : ℤ) - 2^47) else (q (2*i) : ℤ) - 2^47) := by
  obtain ⟨hl,hh⟩ := even_odd_back (w:=128)
    (fun j hj => lt_of_le_of_lt (hq j hj) (by decide))
  unfold paired at h
  rw [hl,hh] at h
  cases flip
  · rw [Bool.cond_false,Nat.beq_eq] at h
    have e := congrArg (fun z => Lanes.lane 256 z (n-1-i)) h
    rw [read_back (fun j hj => lt_of_le_of_lt (hq (2*j) (by omega)) (by decide)) hi,
      read_back (fun j hj => lt_of_le_of_lt (hq (2*j+1) (by omega)) (by decide)) hi] at e
    rw [Bool.cond_false,e]
  · rw [Bool.cond_true,Nat.beq_eq] at h
    have e : backward 256 n (fun j => q (2*j) + q (2*j+1)) =
        backward 256 n (fun _ => 2^48) := by
      rw [reverse_word,reverse_word]
      rw [reverse_word,reverse_word,Lanes.tiles_eq] at h
      rw [← h]
      exact (Lanes.add _ _ _ _).symm
    have hp (j : ℕ) (hj : j < n) : q (2*j) + q (2*j+1) < base 256 :=
      lt_of_le_of_lt (Nat.add_le_add (hq (2*j) (by omega)) (hq (2*j+1) (by omega))) (by decide)
    have h' := congrArg (fun z => Lanes.lane 256 z (n-1-i)) e
    rw [read_back hp hi,read_back (fun _ _ => by decide) hi] at h'
    rw [Bool.cond_true]
    omega

def small (flip : Bool) (k : ℕ) (x y : Data) :=
  let a := merge flip (2*k) x.word
  let b := odd 128 (2*k) y.word
  Radix.inner 128 (2*k) (2^64) (2^47) (data (weave k a)) (data (weave k b))

theorem small_eq {k : ℕ} {x y : Data} {f g : ℕ → ℤ}
    (hk : 0 < k) (hu : 2*k ≤ 11200)
    (hx : Represents false 128 (2*(2*k)) (2^63) (2^64) x f)
    (hy : Represents true 128 (2*(2*k)) (2^47) (2^48) y g)
    {flip : Bool} (h : paired flip (2*k) y.word = true) :
    small flip k x y = ∑ i ∈ range (2*(2*k)), f i * g i := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  have hp' := fun i hi => (hp i hi).1
  have hq' := fun i hi => (hq i hi).1
  have ha := combined_bound (n:=2*k) flip hp'
  have hb (i : ℕ) (hi : i < 2*k) : q (2*i) ≤ 2^48 := hq' _ (by omega)
  have he := (even_odd_back (w:=128)
    (fun i hi => lt_of_le_of_lt (hq' i hi) (by decide))).2
  change Radix.inner 128 (2*k) _ _
    (data (weave k (merge flip (2*k) (forward 128 (2*(2*k)) p))))
    (data (weave k (odd 128 (2*k) (backward 128 (2*(2*k)) q)))) = _
  rw [merge_eq flip hp',he,packed_weave (fun i hi => lt_of_le_of_lt (ha i hi) (by decide)),
    backward_weave (fun i hi => lt_of_le_of_lt (hb i hi) (by decide)),
    product_eq (by omega) hu (fun i hi => ha _ (perm_lt hi)) (fun i hi => hb _ (perm_lt hi))]
  rw [perm_sum k (fun i => ((combined flip p i : ℤ) - 2^64) * ((q (2*i) : ℤ) - 2^47)),
    pairs (2*k)]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have rel := paired_eq flip hq' h i hi
  have hp₀ := (hp (2*i) (by omega)).2
  have hp₁ := (hp (2*i+1) (by omega)).2
  have hq₀ := (hq (2*i) (by omega)).2
  have hq₁ := (hq (2*i+1) (by omega)).2
  have bound : p (2*i+1) ≤ p (2*i) + 2^64 := by have := hp' (2*i+1) (by omega); omega
  cases flip
  · simp only [combined,Bool.cond_false,Int.natCast_add,hp₀,hp₁,hq₀,hq₁] at rel ⊢
    rw [show g (2*i+1) = g (2*i) by omega]
    ring
  · simp only [combined,Bool.cond_true,Int.natCast_sub bound,Int.natCast_add,hp₀,hp₁,hq₀,hq₁] at rel ⊢
    rw [show g (2*i+1) = -g (2*i) by omega]
    push_cast
    ring

/-- Guard the fast path separately for each spectral column. -/
def inner (s : ℕ) (flip : Bool) (x y : Data) :=
  let k := Nat.div s 4
  bif Nat.beq (4*k) s && paired flip (2*k) y.word then small flip k x y
  else Radix.inner 128 s (2^63) (2^47) x y

theorem inner_eq {s : ℕ} {x y : Data} {f g : ℕ → ℤ}
    (hs : 0 < s) (hu : s ≤ 11200)
    (hx : Represents false 128 s (2^63) (2^64) x f)
    (hy : Represents true 128 s (2^47) (2^48) y g) (flip : Bool) :
    inner s flip x y = Radix.inner 128 s (2^63) (2^47) x y := by
  unfold inner
  dsimp only
  generalize Nat.div s 4 = k
  cases h : Nat.beq (4*k) s && paired flip (2*k) y.word with
  | false => rfl
  | true =>
    rw [Bool.and_eq_true,Nat.beq_eq] at h
    rw [Bool.cond_true,TrackHigh.inner_eq hs hu hx hy]
    have he : s = 2*(2*k) := by omega
    rw [he] at hx hy ⊢
    exact small_eq (by omega) (by omega) hx hy h.2

def dot (s i j : ℕ) (x y : Data) :=
  let t := bif imaginary j then inner s true x y else inner s false x y
  flipSign i (flipSign j t)

theorem dot_eq {s i j : ℕ} {x y : Data} {f g : ℕ → ℤ}
    (hs : 0 < s) (hu : s ≤ 11200)
    (hx : Represents false 128 s (2^63) (2^64) x f)
    (hy : Represents true 128 s (2^47) (2^48) y g) :
    dot s i j x y = TrackHigh.dot s i j x y := by
  rw [dot,inner_eq hs hu hx hy,inner_eq hs hu hx hy]
  cases imaginary j <;> rfl

#print axioms dot_eq
end TrackHigh.Paired
