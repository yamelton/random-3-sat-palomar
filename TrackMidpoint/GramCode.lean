module
public import TrackMidpoint.GramCut
import all TrackMidpoint.GramCut
@[expose] public section


/-! A shared prefix of indexed entries is resolved once for every
subsequent Gram row. All arithmetic tests are still applied separately. -/
namespace TrackMidpoint.GramPrefix
open TrackBatch Radix Gram
open TrackPower.Dense (lane)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Probe := Nat → Nat → Line → Bool
abbrev History := Probe → Bool

def history (W : Nat → Nat) (p : Plan) (n : Nat) : History :=
  fun f => allBelow (fun j => f j (W j) (p j)) n

def empty : History := fun _ => true

def more (acc : History) (j w : Nat) (l : Line) : History :=
  fun f => acc f && f j w l

theorem none (W : Nat → Nat) (p : Plan) : empty = history W p 0 := rfl

theorem extend (W : Nat → Nat) (p : Plan) (j : Nat) (acc : History) (w : Nat) (l : Line)
    (h : acc = history W p j) (hw : w = W j) (hl : l = p j) :
    more acc j w l = history W p (j+1) := by
  rw [h,hw,hl]
  rfl

def inspect (n : Nat) (e : Int) (i w : Nat) (a : Line) : Probe :=
  fun j z b =>
    let k := Nat.add j 1
    let x := left k ⟨a.word,a.total⟩
    let y := right n k ⟨b.rev,b.total⟩
    let r := bif Nat.ble j i then
        Nat.land (Nat.shiftRight a.word (Nat.mul 96 j)) 2147483647 else bias
    let d := bif Nat.ble j j then
        Nat.land (Nat.shiftRight b.word (Nat.mul 96 j)) 2147483647 else bias
    sideTest (TrackPower.Dense.digit 64 w j) (TrackPower.Dense.digit 64 z i) r d
      (pos 96 k bias bias x y) (neg bias bias x y) e.toNat

def coded (W : Nat → Nat) (n : Nat) (s e : Int) (p : Plan) (i : Nat) (q : History) :=
  rowValid n p i && q (inspect n e i (W i) (p i)) && diagonal (lane W) n s e p i

theorem row_of (W : Nat → Nat) (n : Nat) (s e : Int) (p : Plan) (i : Nat) (q : History)
    (he : q = history W p i) (h : coded W n s e p i q = true) :
    row (lane W) n s e p i = true := by
  rw [he] at h
  exact h

#print axioms row_of
end TrackMidpoint.GramPrefix
