module
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-! Arithmetic in independent unsigned lanes. The bounds below prevent
interference between adjacent bits when evaluating many fixed-point
products and divisions together. -/
namespace TrackMidpoint.Lanes
open TrackBatch Radix TrackPower.Dense Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem append (w n m : Nat) (f : Nat → Nat) :
    forward w (n+m) f = forward w n f + forward w m (fun i => f (n+i)) * (2^w)^n := by
  have he := congrArg Data.word (packed_add false w n m f)
  change forward w (n+m) f = forward w n f + (forward w m (fun i => f (n+i)) <<< (w*n)) at he
  rw [Nat.shiftLeft_eq,pow_mul] at he
  exact he

theorem congr (w n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    forward w n f = forward w n g :=
  congrArg Data.word (packed_ext false w n h)

theorem upper {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2^w) :
    forward w n f < (2^w)^n := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    have ht : f n + 1 ≤ 2^w := hf n (Nat.lt_succ_self _)
    rw [append,pow_succ']
    have hh := Nat.mul_le_mul_right ((2^w)^n) ht
    rw [Nat.add_mul,Nat.one_mul] at hh
    rw [show forward w 1 (fun i => f (n+i)) = f n by simp [forward],Nat.add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left h _) hh

theorem digit_forward {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2^w)
    (j : Nat) (hj : j < n) : digit w (forward w n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h := hf 0 (Nat.zero_lt_succ _)
    have he : forward w (n+1) f = push w (f 0) (forward w n fun i => f (1+i)) := by
      rw [Nat.add_comm n 1,append,push_eq,pow_one]
      simp [forward]
    rw [he]
    cases j with
    | zero => exact first h _
    | succ j =>
      rw [rest h,ih (fun i hi => hf (1+i) (by omega)) j (by omega),Nat.add_comm 1 j]

theorem ext {w n x y : Nat} (hx : x < (2^w)^n) (hy : y < (2^w)^n)
    (he : ∀ i < n, digit w x i = digit w y i) : x = y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ n ih =>
    have hp : (0:Nat) < 2^w := by positivity
    rw [pow_succ] at hx hy
    have hh := ih ((Nat.div_lt_iff_lt_mul hp).2 hx) ((Nat.div_lt_iff_lt_mul hp).2 hy)
    have h : x/2^w = y/2^w := by
      apply hh
      intro i hi
      have e := he (i+1) (by omega)
      simp only [digit_eq,pow_succ' (2^w:Nat) i,← Nat.div_div_eq_div_mul] at e ⊢
      exact e
    have h₀ := he 0 (by omega)
    simp only [digit_eq,pow_zero,Nat.div_one] at h₀
    exact (Nat.mod_add_div x (2^w)).symm.trans (by rw [h,h₀,Nat.mod_add_div])

theorem scale (w n c : Nat) (f : Nat → Nat) :
    c * forward w n f = forward w n (fun i => c * f i) := by
  simp only [forward,mul_sum,mul_assoc]

theorem add (w n : Nat) (f g : Nat → Nat) :
    forward w n f + forward w n g = forward w n (fun i => f i + g i) := by
  simp only [forward,add_mul,sum_add_distrib]

theorem sum (w n r : Nat) (f : Nat → Nat → Nat) :
    ∑ k ∈ range r, forward w n (f k) = forward w n (fun i => ∑ k ∈ range r, f k i) := by
  simp only [forward,sum_mul]
  exact sum_comm

def ones (w n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1)
    (Nat.sub (Nat.shiftLeft 1 w) 1)

theorem ones_eq {w : Nat} (hw : 0 < w) (n : Nat) :
    ones w n = forward w n (fun _ => 1) := by
  have h : 1 < (2:Nat)^w := Nat.one_lt_two_pow hw.ne'
  have he (m : Nat) :
      1 + (2^w-1) * forward w m (fun _ => 1) = (2^w)^m := by
    induction m with
    | zero => simp [forward]
    | succ m ih =>
      rw [append,show forward w 1 (fun _ => 1) = 1 by simp [forward],Nat.one_mul,
        Nat.mul_add,← Nat.add_assoc,ih,pow_succ' (2^w:Nat) m,Nat.add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h.le]
  change ((1 <<< (w*n))-1)/((1 <<< w)-1) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,pow_mul,← he,
      Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

def divide (n z : Nat) :=
  Nat.land (Nat.shiftRight z 46) (Nat.mul (Nat.sub (Nat.pow 2 82) 1) (ones 128 n))

theorem divide_eq {n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2^128) :
    divide n (forward 128 n f) = forward 128 n (fun i => f i / 2^46) := by
  let mask := forward 128 n (fun _ => 2^82-1)
  have hm : mask < (2^128)^n := upper (fun _ _ => by decide)
  have hz : forward 128 n (fun i => f i / 2^46) < (2^128)^n :=
    upper (fun i hi => Nat.div_lt_of_lt (hf i hi))
  change ((forward 128 n f >>> 46) &&& ((2^82-1)*ones 128 n)) = _
  rw [ones_eq (by decide),scale]
  simp only [Nat.mul_one]
  refine ext (lt_of_le_of_lt Nat.and_le_right hm) hz ?_
  intro i hi
  rw [digit_forward (fun j hj => Nat.div_lt_of_lt (hf j hj)) _ hi]
  have hmask := digit_forward (w:=128) (n:=n) (f:=fun _ => 2^82-1)
    (fun _ _ => show (2^82-1:Nat)<2^128 from by decide) i hi
  have hvalue := digit_forward hf i hi
  rw [digit_eq,←pow_mul] at hmask hvalue
  rw [digit_eq,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow,hmask,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (show (2^82:Nat) ∣ 2^128 by decide),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm (2^46:Nat),
    ← Nat.div_div_eq_div_mul,← Nat.mod_mul_right_div_self,show (2^46:Nat)*2^82 = 2^128 by decide,
    hvalue]

#print axioms divide_eq
end TrackMidpoint.Lanes
