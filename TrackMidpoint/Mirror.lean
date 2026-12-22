module
public import TrackMidpoint.Lanes
import all TrackMidpoint.Lanes
@[expose] public section


/-! Reversing one word at a time takes linear many kernel calls to
extract digits. Reversal by swapping successively wider adjacent blocks
takes one shift-and-mask step per level of the binary partition. -/
namespace TrackMidpoint.Mirror
open TrackBatch Radix TrackPower.Dense
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

theorem backward_append (w n m : Nat) (f : Nat → Nat) :
    backward w (n+m) f =
      backward w n f * (2^w)^m + backward w m (fun i => f (n+i)) := by
  have he := congrArg Data.word (packed_add true w n m f)
  change backward w (n+m) f =
    (backward w n f <<< (w*m)) + backward w m (fun i => f (n+i)) at he
  rw [Nat.shiftLeft_eq,pow_mul] at he
  exact he

theorem pairs (w n : Nat) (f : Nat → Nat) :
    forward w (2*n) f =
      forward (w*2) n (fun i => f (2*i) + f (2*i+1)*2^w) := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [Nat.mul_succ,Lanes.append,Lanes.append (w*2) n 1,ih,pow_mul (2:Nat) w 2,
      pow_mul (2^w:Nat) 2 n]
    have he (f : Nat → Nat) : forward w 2 f = f 0 + f 1 * 2^w := by
      rw [show (2:Nat)=1+1 from rfl,Lanes.append]
      simp [forward]
    rw [he,show forward (w*2) 1 (fun i => f (2*(n+i)) + f (2*(n+i)+1)*2^w) =
      f (2*n)+f (2*n+1)*2^w by simp [forward],Nat.add_zero]

def odds (w n z : Nat) :=
  Nat.land z (Nat.mul (Nat.sub (Nat.shiftLeft 1 w) 1) (Lanes.ones (Nat.mul w 2) n))

theorem odds_eq {w n : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < 2*n, f i < 2^w) {b : Nat} (hb : b ≤ 1) :
    odds w n (forward w (2*n) f >>> (w*b)) = forward (w*2) n (fun i => f (2*i+b)) := by
  have hp : (2:Nat)^w ≤ 2^(w*2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 2^w-1 < (2:Nat)^(w*2) := by have := Nat.two_pow_pos w; omega
  have hz : forward (w*2) n (fun i => f (2*i+b)) < (2^(w*2))^n :=
    Lanes.upper (fun i hi => lt_of_lt_of_le (hf (2*i+b) (by omega)) hp)
  change ((forward w (2*n) f >>> (w*b)) &&& ((1 <<< w)-1)*Lanes.ones (w*2) n) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,Lanes.ones_eq (by omega),Lanes.scale]
  simp only [Nat.mul_one]
  refine Lanes.ext (lt_of_le_of_lt Nat.and_le_right (Lanes.upper (fun _ _ => hc))) hz ?_
  intro i hi
  rw [Lanes.digit_forward (fun j hj => lt_of_lt_of_le (hf (2*j+b) (by omega)) hp) i hi]
  have hm := Lanes.digit_forward (w:=w*2) (n:=n) (f:=fun _ => 2^w-1)
    (fun _ _ => hc) i hi
  have hv := Lanes.digit_forward hf (2*i+b) (by omega)
  rw [digit_eq,←pow_mul] at hm hv
  rw [digit_eq,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow,hm,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show w ≤ w*2 by omega)),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,
    show w*b+w*2*i=w*(2*i+b) by ring,hv]

def swap (w n z : Nat) :=
  Nat.add (odds w n (Nat.shiftRight z w)) (Nat.shiftLeft (odds w n z) w)

theorem swap_eq {w n : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < 2*n, f i < 2^w) :
    swap w n (forward w (2*n) f) =
      forward (w*2) n (fun i => f (2*i)*2^w + f (2*i+1)) := by
  have h₀ := odds_eq hw hf (Nat.zero_le 1)
  have h₁ := odds_eq hw hf (le_refl 1)
  simp only [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero] at h₀
  simp only [Nat.mul_one] at h₁
  change odds w n (forward w (2*n) f >>> w) + (odds w n (forward w (2*n) f) <<< w) = _
  rw [h₀,h₁,Nat.shiftLeft_eq,Nat.mul_comm _ (2^w),Lanes.scale,Lanes.add]
  exact Lanes.congr _ _ fun i _ => by rw [Nat.add_comm,Nat.mul_comm]

def flip (w : Nat) (depth : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ z => z)
    (fun d rec n z => swap (Nat.mul w (Nat.pow 2 d)) n (rec (Nat.mul 2 n) z)) depth

theorem backward_upper {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2^w) :
    backward w n f < (2^w)^n := by
  induction n generalizing f with
  | zero => simp [backward]
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    have ht := hf n (Nat.lt_succ_self _)
    rw [backward_append,pow_one,pow_succ (2^w:Nat) n,
      show backward w 1 (fun i => f (n+i)) = f n by simp [backward]]
    exact lt_of_lt_of_le (Nat.add_lt_add_left ht _) (by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (2^w) h)

theorem flip_eq {w d n : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < 2^d*n, f i < 2^w) :
    flip w d n (forward w (2^d*n) f) =
      forward (w*2^d) n (fun i => backward w (2^d) (fun j => f (2^d*i+j))) := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero,Nat.one_mul,Nat.mul_one]
    change forward w n f = _
    exact Lanes.congr _ _ fun i _ => by simp [backward]
  | succ d ih =>
    change swap (w*2^d) n (flip w d (2*n) (forward w (2^(d+1)*n) f)) = _
    rw [pow_succ,Nat.mul_assoc] at hf ⊢
    rw [ih hf,swap_eq (by positivity) (fun i hi => ?_),← Nat.mul_assoc w]
    · refine Lanes.congr _ _ fun i _ => ?_
      rw [Nat.mul_two (2^d),backward_append,pow_mul (2:Nat) w (2^d)]
      congr 2
      · congr 1
        funext j
        congr 1
        ring
      · funext j
        congr 1
        ring
    · rw [pow_mul]
      refine backward_upper (fun j hj => hf (2^d*i+j) ?_)
      exact lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (2^d) hi)

def mirror (w depth n z : Nat) :=
  Nat.shiftRight (flip w depth 1 z) (Nat.mul w (Nat.sub (Nat.pow 2 depth) n))

theorem mirror_eq {w depth n : Nat} {f : Nat → Nat} (hw : 0 < w) (hn : n ≤ 2^depth)
    (hf : ∀ i < n, f i < 2^w) :
    mirror w depth n (forward w n f) = backward w n f := by
  let g (i : Nat) := if i < n then f i else 0
  have hg (i : Nat) (_ : i < 2^depth*1) : g i < 2^w := by
    unfold g
    split
    · exact hf i ‹_›
    · exact Nat.two_pow_pos _
  have he := flip_eq hw hg
  rw [Nat.mul_one,show forward (w*2^depth) 1
      (fun i => backward w (2^depth) (fun j => g (2^depth*i+j))) = backward w (2^depth) g by
        simp [forward],← Nat.add_sub_of_le hn,Lanes.append,backward_append] at he
  have ge : (fun i => g (n+i)) = fun _ => 0 := by
    funext i
    exact if_neg (by omega)
  have f₁ : forward w n g = forward w n f :=
    Lanes.congr _ _ fun i hi => if_pos hi
  have f₂ : backward w n g = backward w n f :=
    congrArg Data.word (packed_ext true w n (f:=g) (g:=f) fun i hi => if_pos hi)
  have z₁ (m : Nat) : forward w m (fun _ => 0) = 0 := by simp [forward]
  have z₂ (m : Nat) : backward w m (fun _ => 0) = 0 := by simp [backward]
  simp only [ge,f₁,f₂,z₁,z₂,Nat.zero_mul,Nat.add_zero] at he
  change flip w depth 1 (forward w n f) >>> (w*(2^depth-n)) = _
  rw [he,Nat.shiftRight_eq_div_pow,pow_mul,Nat.mul_div_cancel _ (by positivity)]

#print axioms mirror_eq
end TrackMidpoint.Mirror
