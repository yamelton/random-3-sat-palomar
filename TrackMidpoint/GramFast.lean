module
public import TrackMidpoint.GramCode
import all TrackMidpoint.GramCode
public import TrackMidpoint.Mirror
import all TrackMidpoint.Mirror
@[expose] public section


/-! A constant number of full-word checks verifies all 830 bounds,
all trailing zero coefficients and the total. Ten swaps verify the
reversed word. These checks imply the original row validation. -/
namespace TrackMidpoint.GramPrefix
open TrackBatch Radix Gram Finset
open TrackPower.Dense (lane digit_eq)
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

def quick (n : Nat) (p : Plan) (i : Nat) :=
  let a := p i
  let k := Nat.mul 96 (Nat.add i 1)
  let mask := Lanes.ones 96 n
  Nat.beq (Nat.land a.word (Nat.mul 2147483647 mask)) a.word &&
  Nat.beq (Nat.shiftRight a.word k) (Nat.shiftRight (Nat.mul bias mask) k) &&
  Nat.beq (Mirror.mirror 96 10 n a.word) a.rev &&
  Nat.beq (Nat.mod a.word 79228162514264337593543950335) a.total

theorem upper_equal {x y i j : Nat} (h : i < j)
    (he : x >>> (96*(i+1)) = y >>> (96*(i+1))) :
    TrackPower.Dense.digit 96 x j = TrackPower.Dense.digit 96 y j := by
  rw [digit_eq,digit_eq,show j=i+1+(j-(i+1)) by omega,pow_add,
    ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_mul] at he
  exact congrArg (fun z => z/(2^96)^(j-(i+1))%2^96) he

theorem quick_sound {n i : Nat} {p : Plan} (hn : n ≤ 1024) (h : quick n p i = true) :
    rowValid n p i = true := by
  simp only [quick,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨hm,ht⟩,hr⟩,hs⟩ := h
  change (p i).word &&& ((2^31-1)*Lanes.ones 96 n) = (p i).word at hm
  change (p i).word >>> (96*(i+1)) = (bias*Lanes.ones 96 n) >>> (96*(i+1)) at ht
  change (p i).word % (2^96-1) = (p i).total at hs
  rw [Lanes.ones_eq (by decide),Lanes.scale] at hm ht
  simp only [Nat.mul_one] at hm ht
  have hc : 2^31-1 < (2:Nat)^96 := by decide
  have hf (j : Nat) (_ : j < n) : digit p i j < (2:Nat)^96 :=
    lt_trans (digit_bound _ _ _) (by decide)
  have he : (p i).word = forward 96 n (digit p i) := by
    have hu : (p i).word < (2^96)^n := by
      exact hm ▸ lt_of_le_of_lt Nat.and_le_right
        (Lanes.upper (n:=n) (f:=fun _ => 2^31-1) (fun _ _ => hc))
    refine Lanes.ext hu (Lanes.upper hf) ?_
    intro j hj
    rw [Lanes.digit_forward hf j hj,digit]
    by_cases hji : j ≤ i
    · rw [Nat.ble_eq_true_of_le hji,cond_true]
      have hmask := Lanes.digit_forward (w:=96) (n:=n) (f:=fun _ => 2^31-1)
        (fun _ _ => hc) j hj
      rw [digit_eq,←pow_mul] at hmask
      conv_lhs => rw [← hm]
      change _ = ((p i).word >>> (96*j)) &&& (2^31-1)
      rw [digit_eq,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow,hmask,
        Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (show (2^31:Nat) ∣ 2^96 by decide),Nat.shiftRight_eq_div_pow]
    · have hji' : Nat.ble j i = false := by simp [← Bool.not_eq_true,hji]
      rw [hji',cond_false,upper_equal (lt_of_not_ge hji) ht]
      exact Lanes.digit_forward (fun _ _ => show bias < 2^96 from by decide) j hj
  rw [he,Mirror.mirror_eq (by decide) hn hf] at hr
  have hv : ∑ j ∈ range n, digit p i j < 2^96-1 := by
    calc
      _ ≤ ∑ _ ∈ range n, cap := sum_le_sum fun _ _ => (digit_bound _ _ _).le
      _ = n*cap := by simp
      _ ≤ 1024*cap := Nat.mul_le_mul_right _ hn
      _ < _ := by decide
  rw [he,mod_total,Nat.mod_eq_of_lt hv] at hs
  have check (b : Bool) : chunks b 96 (digit p i) 12 n 0 = packed b 96 n (digit p i) := by
    rw [chunks_eq _ _ _ _ _ _ (by omega)]
    simp only [Nat.zero_add]
  simp only [rowValid,check,Bool.and_eq_true,Nat.beq_eq]
  exact ⟨⟨he,hr.symm⟩,hs.symm⟩

def rapid (W : Nat → Nat) (n : Nat) (s e : Int) (p : Plan) (i : Nat) (q : History) :=
  quick n p i && q (inspect n e i (W i) (p i)) && diagonal (lane W) n s e p i

theorem rapid_ok (W : Nat → Nat) (n : Nat) (s e : Int) (p : Plan) (i : Nat) (q : History)
    (hn : Nat.ble n 1024 = true) (he : q = history W p i) (h : rapid W n s e p i q = true) :
    row (lane W) n s e p i = true := by
  apply row_of W n s e p i q he
  simp only [rapid,coded,Bool.and_eq_true] at h ⊢
  exact ⟨⟨quick_sound (Nat.le_of_ble_eq_true hn) h.1.1,h.1.2⟩,h.2⟩

#print axioms rapid_ok
end TrackMidpoint.GramPrefix
