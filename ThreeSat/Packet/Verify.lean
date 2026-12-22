module
public import ThreeSat.Packet.Proposals
public meta import ThreeSat.Packet.Proposals
@[expose] public section


namespace ThreeSat.Packet

theorem form_left : shape true left = true := by native_decide
theorem form_right : shape false right = true := by native_decide
theorem passed_left : pass true left = true := by native_decide
theorem passed_right : pass false right = true := by native_decide

end ThreeSat.Packet
