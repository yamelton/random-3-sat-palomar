module
public import TrackMidpoint.Lanes
import all TrackMidpoint.Lanes
@[expose] public section


/-! Equivalent row assembler using a single countdown over literal
indices. Each slot is required to be positive and narrower than 64 bits. -/
namespace TrackMidpoint.Low
open TrackPower.Dense
set_option maxHeartbeats 100000

def stream (f : Nat → Nat) (n : Nat) : Nat × Bool :=
  Nat.rec (motive := fun _ => Nat × Bool) (0,true)
    (fun i a =>
      let q := f i
      (Nat.add a.1 (Nat.shiftLeft q (Nat.mul 64 i)),a.2 && fits 64 q && Nat.ble 1 q)) n

theorem snoc (w : Nat) (f : Nat → Nat) (n i : Nat) :
    assemble w f (n+1) i =
      let q := f (i+n)
      let a := assemble w f n i
      (a.1 + (q <<< (w*n)),a.2 && fits w q && Nat.ble 1 q) := by
  induction n generalizing i with
  | zero => simp [assemble,push_eq]
  | succ n ih =>
    rw [assemble,ih]
    simp only [assemble,show i+1+n = i+(n+1) by omega]
    simp only [Prod.mk.injEq,push_eq,Nat.shiftLeft_eq,Bool.and_assoc]
    rw [Nat.mul_succ w n,pow_add]
    constructor
    · ring
    · simp

theorem stream_eq (f : Nat → Nat) (n : Nat) : stream f n = assemble 64 f n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snoc,← ih,Nat.zero_add]
    rfl

theorem checked (f : Nat → Nat) (n z : Nat) (h : stream f n = (z,true)) :
    assemble 64 f n 0 = (z,true) := by rw [← stream_eq,h]

#print axioms checked
end TrackMidpoint.Low
