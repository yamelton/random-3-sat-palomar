module
public import SatSignal
import all SatSignal
@[expose] public section


/-! Midpoint and error conditions for the two real factors and the
two coordinates of the phase. The phase midpoint has bias 2D. -/
namespace TrackMidpoint.Charge
open ThreeSat.Enclosure

def Positive (x : Box) (m limit : Nat) : Prop :=
  x.mid = (m : Int) ∧ (m : Int) ≤ (limit : Int) * D ∧ 0 ≤ x.err ∧ x.err ≤ 2^115

def Phase (x : Box) (z : Nat) : Prop :=
  x.mid + 2*D = (z : Int) ∧ (z : Int) ≤ 4*D ∧ 0 ≤ x.err ∧ x.err ≤ 2^115

instance (x : Box) (m limit : Nat) : Decidable (Positive x m limit) := by
  unfold Positive
  infer_instance

instance (x : Box) (z : Nat) : Decidable (Phase x z) := by
  unfold Phase
  infer_instance

end TrackMidpoint.Charge
