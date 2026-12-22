module
public import CertifiedDecision
public import SatFront
import all SatFront
public meta import SatFront
public import SatRear
import all SatRear
public meta import SatRear
public import SatOperator
import all SatOperator
public meta import SatOperator
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


/-! Integer checks for the two real-input operator bounds. -/
namespace ThreeSat.Radar

open Packet

theorem front_op : opCheck true left.size frontData = true := by record_decision
theorem rear_op : opCheck false right.size rearData = true := by record_decision

end ThreeSat.Radar
