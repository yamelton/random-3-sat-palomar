module
public import SatFront
public meta import SatFront
public import SatRear
public meta import SatRear
public import SatOperator
public meta import SatOperator
public import ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


/-! Integer checks for the two real-input operator bounds. -/
namespace ThreeSat.Radar

open Packet

theorem front_op : opCheck true left.size frontData = true := by native_decide
theorem rear_op : opCheck false right.size rearData = true := by native_decide

end ThreeSat.Radar
