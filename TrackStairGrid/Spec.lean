module
public import SatOmit
import all SatOmit
@[expose] public section


/-! Integer coverage for a mesh with an even rear prefix in each front row. -/
namespace TrackStairGrid
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint ThreeSat.Enclosure ThreeSat.Packet

def covers (A B : Chart) (n : Nat) (m : Nat → Nat) (k : Int) : Bool :=
  decide (n ≤ A.size ∧
    (rangeAll n fun i => decide (m i ≤ B.size ∧ m i % 2 = 0)) = true ∧
    (Midpoint.base * 1000 + 1000 - k) * D^2 ≤
      10^12 * Radar.total n (fun i => lower true (pick A i) * subtotal false B (m i)))

end TrackStairGrid
