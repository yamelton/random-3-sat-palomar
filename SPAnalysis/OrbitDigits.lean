module
public import SPAnalysis.OrbitGrid
import all SPAnalysis.OrbitGrid
public import Mathlib.Tactic.NormNum
@[expose] public section


namespace SPA.Global.Grid
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def digit (a t : ℕ) := (a >>> (gridBits-8*t)) &&& 255
def restBits (a : ℕ) : ℤ := a &&& ((1 <<< (gridBits-32))-1)

def digitProduct (a : ℕ) : ℕ → Grid
  | 0 => ⟨gridOne,gridOne⟩
  | t+1 =>
    let p := digitProduct a t
    let f := (expTables[t]!)[digit a t]!
    ⟨downProduct p.lo f.lo,upProduct p.hi f.hi⟩

theorem exp_repr (x : ℤ) :
    gridExpPoint x =
    let a := (-min x 0).toNat
    if a≥64*gridOne.toNat then ⟨0,1⟩ else
    let p := digitProduct a 5
    let r := restBits a
    ⟨max 0 (downProduct p.lo (gridOne-r)),min gridOne (upProduct p.hi (gridOne-r+1))⟩ := by
  unfold gridExpPoint
  dsimp only
  split
  · rfl
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl

theorem digit_eq (a t : ℕ) : digit a t = a/2^(gridBits-8*t)%256 := by
  unfold digit
  rw [show 255=2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

theorem rest_eq (a : ℕ) : restBits a=((a%2^28:ℕ):ℤ) := by
  change ((a &&& (2^28-1) : ℕ):ℤ)=_
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem decompose (a : ℕ) (ha : a < 64*gridOne.toNat) :
    digit a 0*2^60 + digit a 1*2^52 + digit a 2*2^44 +
    digit a 3*2^36 + digit a 4*2^28 + a%2^28=a := by
  simp only [digit_eq,gridBits] at *
  norm_num [gridOne,gridBits] at *
  omega

end SPA.Global.Grid
