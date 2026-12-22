module
public import SatRear
public meta import SatRear
public import SatSignal
public meta import SatSignal
public import ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


/-! Numerical part of the rear transform certificate. -/
namespace ThreeSat.Radar

open Packet

theorem rearData_size : rearData.size = 11200 := by native_decide
theorem rearData_ready : ready right.size rearData = true := by native_decide
theorem rearData_run : run false right rearData = true := by native_decide

end ThreeSat.Radar
