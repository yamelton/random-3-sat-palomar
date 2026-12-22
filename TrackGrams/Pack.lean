module
public import TrackGrams.Loop
import all TrackGrams.Loop
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.Global.PackedMap SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open private SPA.Global.packAux from GlobalAudit.Packed

def digitAt (a : Array ℤ) (bias : ℤ) (start i : ℕ) : ℕ :=
  (a[start+i]! - bias).toNat

theorem pack_eq (a : Array ℤ) (bias : ℤ) (start len fuel : ℕ) :
    SPA.Global.packAux a bias start len fuel = encode laneBase len (digitAt a bias start) := by
  induction fuel generalizing start len with
  | zero =>
    rw [SPA.Global.packAux]
    let P (i p : ℕ) := p = encode laneBase i (digitAt a bias (start+len-i))
    let step (j p : ℕ) := (p <<< laneBits) + (a[start+len-1-j]!-bias).toNat
    have result : P len (sweep len 0 step) := by
      apply sweeping
      · rfl
      intro i hi p he
      simp only [P,step] at *
      rw [he,encode,Nat.shiftLeft_eq,add_comm,mul_comm]
      have h : (fun k => digitAt a bias (start+len-(i+1)) (k+1)) =
          digitAt a bias (start+len-i) := by
        funext k
        simp only [digitAt,show start+len-(i+1)+(k+1)=start+len-i+k by omega]
      rw [h]
      simp only [digitAt,Nat.add_zero,show start+len-1-i=start+len-(i+1) by omega,laneBase]
    simp only [P,Nat.add_sub_cancel] at result
    exact result
  | succ f ih =>
    rw [SPA.Global.packAux]
    rw [ih,ih,Nat.shiftLeft_eq,pow_mul,mul_comm _ ((2^laneBits)^(len/2))]
    have h : digitAt a bias (start+len/2) =
        fun i => digitAt a bias start (len/2+i) := by
      funext i
      simp only [digitAt,add_assoc]
    rw [h,← show laneBase = 2^laneBits from rfl,← encode_split,
      Nat.add_sub_of_le (Nat.div_le_self len 2)]

theorem encode_lt {n : ℕ} (d : ℕ → ℕ) (h : ∀ i < n, d i < laneBase) :
    encode laneBase n d < laneBase ^ n := by
  induction n generalizing d with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,pow_succ']
    have a := h 0 (by omega)
    have b := ih (fun i => d (i+1)) (fun i hi => h (i+1) (by omega))
    have c := Nat.mul_le_mul_left laneBase b
    rw [Nat.mul_succ] at c
    omega

theorem pieces_encode {n : ℕ} (d : ℕ → ℕ) (h : ∀ i < n, d i < laneBase) (i : ℕ) (hi : i < n) :
    pieces (encode laneBase n d) i = d i := by
  have E := lane_encode (B:=laneBase) (by decide) d h i hi
  simpa only [pieces,lane,laneBase,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul] using E

end TrackGrams
