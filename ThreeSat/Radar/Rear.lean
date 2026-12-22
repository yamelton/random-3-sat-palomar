module
public import CertifiedDecision
public import SatRear
import all SatRear
public meta import SatRear
public import SatSignal
import all SatSignal
public meta import SatSignal
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


/-! Numerical part of the rear transform certificate. -/
namespace ThreeSat.Radar

open Packet

theorem rearData_size : rearData.size = 11200 := by record_decision
theorem rearData_ready : ready right.size rearData = true := by record_decision
theorem rearData_run : run false right rearData = true := by record_decision

end ThreeSat.Radar
