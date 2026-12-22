module
public import SatLow
import all SatLow
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-! Division in the final retained matrix. We first add a known bias to
the numerator. A strictly positive encoded quotient certifies that the
natural subtraction did not truncate any negative intermediate. -/
namespace TrackMidpoint.Low
open ThreeSat Packet Cascade
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

structure Factor where
  d : Nat
  m : Nat
  deriving Inhabited

def diag (gap i j : Nat) := bif Nat.beq i j then gap else 0

def factor (u v : Factor) := Nat.mul 12800353 (Nat.mul u.d v.d)

def credit (gap theta : Nat) (u v : Factor) (i j : Nat) :=
  let fixed := Nat.add (Nat.shiftLeft 1000000 913) (Nat.shiftLeft (diag gap i j) 906)
  let rank := Nat.shiftLeft (Nat.mul theta (Nat.mul u.m v.m)) 94
  Nat.add (Nat.add fixed rank) (Nat.shiftLeft (factor u v) 847)

def debit (u v : Factor) (z : Nat) := Nat.shiftLeft (Nat.mul (factor u v) z) 720

def divide (p q : Nat) := Nat.div (Nat.shiftRight (Nat.sub p q) 850) 1000000

def code (gap theta : Nat) (U : Nat → Factor) (J : Nat → Nat → Nat) (i j : Nat) :=
  divide (credit gap theta (U i) (U j) i j) (debit (U i) (U j) (J i j))

theorem diag_eq (gap i j : Nat) :
    (diag gap i j:Int) = Linear.delta gap i j := by
  by_cases h : i = j
  · subst j
    simp [diag,Linear.delta]
  · have hb : Nat.beq i j = false := by simp [← Bool.not_eq_true,h]
    simp [diag,Linear.delta,h,hb]

theorem divide_eq {p q : Nat} (h : 0 < divide p q) :
    (divide p q:Int) - 2^63 =
      ((p:Int) - q - 1000000*2^913) * Linear.norm / (Limit.scale*reducedScale) := by
  change 0 < ((p-q) >>> 850) / 1000000 at h
  have hh : q ≤ p := by
    by_contra ht
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    exact (by decide : ¬ 0 < ((0:Nat) >>> 850)/1000000) h
  have hd : Limit.scale*reducedScale = (2^850 * 1000000)*Linear.norm := by decide
  have hc : (1000000:Int)*2^913 = (2^850 * 1000000)*2^63 := by decide
  change (((((p-q) >>> 850)/1000000 : Nat) : Int)-2^63) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Int.natCast_ediv,Nat.cast_sub hh,
    hd,Int.mul_ediv_mul_of_pos_left _ _ (by decide),hc,Int.sub_mul_ediv_left _ _ (by decide)]
  rfl

theorem credit_eq (gap theta : Nat) (u v : Factor) (i j z : Nat) :
    (credit gap theta u v i j:Int) - debit u v z - 1000000*2^913 =
      Linear.delta gap i j * reducedScale +
        (theta:Int)*u.m*v.m*Radar.S^2 - bar*u.d*v.d*((z:Int)-2^127)*fDen^2 := by
  change ((((1000000 <<< 913) + (diag gap i j <<< 906) +
    ((theta*(u.m*v.m)) <<< 94) + ((12800353*(u.d*v.d)) <<< 847) : Nat) : Int) -
      ((((12800353*(u.d*v.d))*z) <<< 720 : Nat) : Int) - 1000000*2^913) = _
  have hr : reducedScale = 2^906 := by decide
  have hs : Radar.S^2 = 2^94 := by decide
  have hf : fDen^2 = 2^720 := by decide
  rw [hr,hs,hf,bar]
  simp only [Nat.shiftLeft_eq]
  push_cast
  rw [diag_eq]
  ring

theorem code_eq {gap theta : Nat} {U : Nat → Factor} {J : Nat → Nat → Nat}
    {i j : Nat} (h : 0 < code gap theta U J i j) :
    (code gap theta U J i j:Int)-2^63 =
      (Linear.delta gap i j * reducedScale +
        (theta:Int)*(U i).m*(U j).m*Radar.S^2 -
        bar*(U i).d*(U j).d*((J i j:Int)-2^127)*fDen^2) *
        Linear.norm/(Limit.scale*reducedScale) := by
  unfold code at h ⊢
  rw [divide_eq h,credit_eq]

#print axioms code_eq
end TrackMidpoint.Low
