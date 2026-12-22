module
public import CertifiedDecision
public import SatFront
import all SatFront
public meta import SatFront
public import SatSignal
import all SatSignal
public meta import SatSignal
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


/-! Numerical part of the front transform certificate. -/
namespace ThreeSat.Radar

open Packet

theorem frontData_size : frontData.size = 3400 := by record_decision
theorem frontData_ready : ready left.size frontData = true := by record_decision
theorem frontData_run : run true left frontData = true := by record_decision

end ThreeSat.Radar
