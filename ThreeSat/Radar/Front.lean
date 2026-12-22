module
public import SatFront
public meta import SatFront
public import SatSignal
public meta import SatSignal
public import ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


/-! Numerical part of the front transform certificate. -/
namespace ThreeSat.Radar

open Packet

theorem frontData_size : frontData.size = 3400 := by native_decide
theorem frontData_ready : ready left.size frontData = true := by native_decide
theorem frontData_run : run true left frontData = true := by native_decide

end ThreeSat.Radar
