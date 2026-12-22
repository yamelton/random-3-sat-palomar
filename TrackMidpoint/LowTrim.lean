module
public import TrackMidpoint.LowProgram
import all TrackMidpoint.LowProgram
@[expose] public section


/-! Every term of the final numerator except the rank contribution
is a multiple of 2^720. Discard the common power before adding the
rank term. The order of the floor operations stays exact. -/
namespace TrackMidpoint.Low.Trim
open TrackPower.Dense
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem smaller (a b c d : Nat) :
    (((1000000 <<< 913) + (a <<< 906) + (b <<< 94) + (c <<< 847) - (d <<< 720)) >>> 850) =
      (((1000000 <<< 193) + (a <<< 186) + (b >>> 626) + (c <<< 127) - d) >>> 130) := by
  have pm : 0 < (2:Nat)^720 := by positivity
  simp only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  rw [show (2:Nat)^850 = 2^720*2^130 by decide, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm d,Nat.sub_mul_div,
    show (2:Nat)^847 = 2^127*2^720 by decide,← Nat.mul_assoc c,
    Nat.add_mul_div_right _ _ pm,
    show (2:Nat)^906 = 2^186*2^720 by decide,← Nat.mul_assoc a,
    show (2:Nat)^913 = 2^193*2^720 by decide,← Nat.mul_assoc 1000000,
    ← Nat.add_mul,Nat.add_comm _ (b*2^94),Nat.add_mul_div_right _ _ pm,
    show (2:Nat)^720 = 2^94*2^626 by decide,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity),Nat.add_comm (b/2^626)]

def trimmed (gap theta : Nat) (u : Factor) (i : Nat) : Program.Action :=
  let a := Nat.mul 12800353 u.d
  let b := Nat.mul theta u.m
  let base := Nat.shiftLeft 1000000 193
  let plus := Nat.add base (Nat.shiftLeft gap 186)
  fun j d m word lane =>
    let k := Nat.mul a d
    let x := bif Nat.beq i j then plus else base
    let y := Nat.shiftRight (Nat.mul b m) 626
    let z := Nat.add (Nat.add x y) (Nat.shiftLeft k 127)
    let p := Nat.sub z (Nat.mul k (read word (i/5) lane))
    Nat.div (Nat.shiftRight p 130) 1000000

theorem split_branch (base gap t : Nat) (q : Bool) :
    (bif q then base + (gap <<< t) else base) =
      base + ((bif q then gap else 0) <<< t) := by
  cases q <;> simp [Nat.shiftLeft_eq]

theorem trimmed_eq (gap theta : Nat) (u : Factor) (i : Nat) :
    trimmed gap theta u i = Program.action gap theta u i := by
  funext j d m w l
  let x := read w (i/5) l
  let k := 12800353 * u.d * d
  change (((((bif Nat.beq i j then (1000000 <<< 193) + (gap <<< 186) else (1000000 <<< 193)) +
    ((theta*u.m*m) >>> 626) + (k <<< 127) - k*x) >>> 130)/1000000)) =
    (((((1000000 <<< 913) + (diag gap i j <<< 906) + ((theta*(u.m*m)) <<< 94) +
      ((12800353*(u.d*d)) <<< 847) - ((12800353*(u.d*d)*x) <<< 720)) >>> 850)/1000000))
  rw [smaller,← Nat.mul_assoc theta,← Nat.mul_assoc 12800353,diag,split_branch]

def run (gap theta : Nat) (U : Nat → Factor) (i : Nat) (p : Program.Line) :=
  p Program.step (trimmed gap theta (U i) i)

theorem line_valid (gap theta : Nat) (U : Nat → Factor) (W : Nat → Nat)
    (i z : Nat) (p : Program.Line)
    (hc : p = Program.line U W (i%5) 830) (h : run gap theta U i p = (z,true)) :
    RowOK gap theta U (get W) i z := by
  rw [run,trimmed_eq] at h
  exact Program.line_valid gap theta U W i z p hc h

#print axioms line_valid
end TrackMidpoint.Low.Trim
