module
public import SatSignal
import all SatSignal
@[expose] public section


/-! All widths outside the selected front prefix are zero. The first
5000 units of cost are reserved for the full rectangular mesh. -/
namespace TrackSharpSum
open ThreeSat

def width (n : Nat) (m : Nat → Nat) (i : Nat) := bif Nat.blt i n then m i else 0

def suffix (r : Nat → Int) (w : Nat) := Radar.total 11200 r - Radar.total w r

def loss (n : Nat) (m : Nat → Nat) (F0 F1 R0 R1 : Nat → Int) :=
  Radar.total 3400 fun i =>
    F0 i * suffix R0 (width n m i) + F1 i * suffix R1 (width n m i)

def allowance (k : Int) := (k-5000) * (2^172*10^4)

structure Budget (n : Nat) (m : Nat → Nat) (k : Int) (F0 F1 R0 R1 : Nat → Int) : Prop where
  rows : n ≤ 3400
  widths : ∀ i < n, m i ≤ 11200 ∧ m i%2 = 0
  bound : loss n m F0 F1 R0 R1 ≤ allowance k

end TrackSharpSum

